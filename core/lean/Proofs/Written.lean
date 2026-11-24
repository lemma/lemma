import Proofs.Answers
import Proofs.Dates
import Proofs.Meaning
import Proofs.WrittenApproximations
import Proofs.WrittenDates
import Proofs.WrittenIndices
import Specification.Written

/-! The answers of the generated functions have the meaning of `Specification/Meaning.lean`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## Combinators -/

section Combinators

variable {p : Program} {request : Request} {frames : List Frame} {P : Meaning.Program}
  {σ : Meaning.Request} {α : Analyses} {Φ : Meaning.Frame}

/-- The place has the outcome of the term in the frame. -/
def Means (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (Φ : Meaning.Frame) (α : Analyses) (q : Place) (t : Meaning.Term) :
    Prop :=
  ∃ o, WrittenOut p request frames (α q).outcome o ∧ Meaning.Evaluates P σ Φ t o

/-- A written veto with a reason other than `missing` is one. -/
theorem written_hard {r : Why} {o : Meaning.Outcome} (h : WrittenOut p request frames (.veto r) o)
    (hr : Provenance.IsHard r) : ∃ r', o = .veto r' ∧ r'.Hard := by
  cases h with
  | missing _ => exact absurd hr id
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

theorem walks_walk : IsWalk (fun x : Meaning.Frame × Meaning.Term => Meaning.Evaluates P σ x.1 x.2)
    (Meaning.Walks P σ) :=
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
      ∃ o, WrittenOut p request frames a.outcome o ∧ E t o) →
    ∃ os, W ts os ∧
      ((∃ r r', ((readUntil Reading.Definitive rs).filterMap Reading.hard).head? = some r ∧
        os.getLast? = some (.veto r') ∧ r'.Hard ∧ WrittenOut p request frames (.veto r) (.veto r')) ∨
      ((∀ a ∈ readUntil Reading.Definitive rs, a.hard = none) ∧
        List.Forall₂ (fun a o => WrittenOut p request frames a.outcome o) rs os))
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
          | missing _ => exact hW.lacks he hw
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
      (∀ b ∈ rs.take i, b.hard = none) → ∃ o, WrittenOut p request frames a.outcome o ∧ E t o)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request frames) vs ws →
      (∀ v ∈ vs, ∃ a ∈ rs, a.outcome = .value v) → (strict rs f).outcome = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request frames (f vs) o) :
    ∃ os o, W ts os ∧ Meaning.Strict g os o ∧ WrittenOut p request frames (strict rs f).outcome o := by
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
    have hmem : ∀ o ∈ os, ∃ a ∈ rs, WrittenOut p request frames a.outcome o := fun o ho => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      exact ⟨_, List.getElem_mem _, hget i (by omega) hi⟩
    have hback : ∀ a ∈ rs, ∃ o ∈ os, WrittenOut p request frames a.outcome o := fun a ha => by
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
            {k | ∃ q ∈ union (rs.map Reading.missing), Specification.KeyOf p request frames q k} := by
          ext k
          constructor
          · rintro ⟨K, hK, hk⟩
            obtain ⟨a, ha, hwo⟩ := hmem _ hK
            rcases hsoft a ha with ⟨v, hv⟩ | ⟨K', hK'⟩
            · rw [hv] at hwo; cases hwo
            · rw [hK'] at hwo
              cases hwo
              obtain ⟨q, hq, hqk⟩ := hk
              refine ⟨q, ⟨a.missing, List.mem_map_of_mem ha, ?_⟩, hqk⟩
              simp [Reading.missing, hK', hq]
          · rintro ⟨q, ⟨s, hs, hq⟩, hqk⟩
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
            obtain ⟨o, ho, hwo⟩ := hback a ha
            rcases hsoft a ha with ⟨v, hv⟩ | ⟨K, hK⟩
            · simp [Reading.missing, hv] at hq
            · rw [hK] at hwo
              cases hwo
              simp only [Reading.missing, hK] at hq
              exact ⟨_, ho, q, hq, hqk⟩
        rw [hset]
        refine .missing ?_
        rintro q ⟨s, hs, hq⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
        obtain ⟨o, ho, hwo⟩ := hback a ha
        rcases hsoft a ha with ⟨v, hv⟩ | ⟨K, hK⟩
        · simp [Reading.missing, hv] at hq
        · rw [hK] at hwo
          cases hwo with
          | missing hkeys =>
            simp only [Reading.missing, hK] at hq
            exact hkeys q hq
    · have hval : ∀ a ∈ rs, ∃ v, a.outcome = .value v := fun a ha =>
        (hsoft a ha).resolve_right fun ⟨K, hK⟩ => hm ⟨a, ha, K, hK⟩
      have key : ∀ {qs : List Reading} {os : List Meaning.Outcome},
          List.Forall₂ (fun a o => WrittenOut p request frames a.outcome o) qs os →
          (∀ a ∈ qs, ∃ v, a.outcome = .value v) →
          ∃ ws, os = ws.map Meaning.Outcome.value ∧
            List.Forall₂ (WrittenValue p request frames) (qs.filterMap Reading.value?) ws := by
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
      have hfrom : ∀ v ∈ rs.filterMap Reading.value?, ∃ a ∈ rs, a.outcome = .value v := by
        intro v hv
        obtain ⟨a, ha, hav⟩ := List.mem_filterMap.mp hv
        obtain ⟨w, hw⟩ := hval a ha
        simp only [Reading.value?, hw, Option.some.injEq] at hav
        exact ⟨a, ha, by rw [hw, hav]⟩
      obtain ⟨o, ho, hwo⟩ := hf _ ws hws hfrom hso
      exact ⟨ws.map Meaning.Outcome.value, o, hw, .value ho, by rw [hso]; exact hwo⟩

/-- 7.8: the check of a predicate. -/
theorem check_means {why : Why} {refusal : Nat → Meaning.Reason} {m : Nat} {a : Reading}
    {o : Meaning.Outcome} (hr : WrittenOut p request frames (.veto why) (.veto (refusal m)))
    (ho : WrittenOut p request frames a.outcome o) :
    WrittenOut p request frames (Specification.check why a).outcome (Meaning.check refusal m o) := by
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
      | ratio => exact .value .ratio
      | measure => exact .value .measure
      | owned hi => exact .value (.owned hi)
      | instance' hi => exact .value (.instance' hi)
      | text => exact .value .text
      | date hd => exact .value (.date hd)
      | time => exact .value .time
      | range hlo hhi ho hgt => exact .value (.range hlo hhi ho hgt)
      | index hl hk hi => exact .value (.index hl hk hi)
      | list hl he => exact .value (.list hl he)
    | missing hk => exact .missing hk
    | computation hc => exact .computation hc
    | invalidData hk => exact .invalidData hk
    | user => exact .user

/-- 7.8: the checks of a value. -/
theorem checks_walk {i : Meaning.Instance} {f : Nat → Meaning.Reason} {v : Meaning.Value} :
    IsWalk (fun (c : Meaning.Predicate) o => ∃ o', Meaning.Evaluates P σ (.mk i [.ready v]) c.condition o' ∧
      o = Meaning.check f c.message o') (Meaning.Checks P σ i f v) :=
  ⟨.all, fun ⟨_, h, he⟩ hh => .fails h he.symm hh, fun ⟨_, h, he⟩ hw => .holds h he.symm hw,
    fun ⟨_, h, he⟩ hw => .waits h he.symm hw⟩

open Classical in
/-- 7.5: what `and` or `or` demands. -/
theorem join_means {β : Bool} : ∀ {ps : List Place} {ts : List (Meaning.Frame × Meaning.Term)},
    ps.length = ts.length →
    (∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means p request frames P σ t.1 α q t.2) →
    (∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) →
    ∃ os, Meaning.Joins P σ β ts os ∧
      (((∃ a ∈ readUntil (Reading.Decides β) (ps.map α), a.Absorbs β) ∧
        .value (.boolean β) ∈ os) ∨
      ((∀ a ∈ readUntil (Reading.Decides β) (ps.map α), ¬ a.Absorbs β) ∧
        List.Forall₂ (fun q o => WrittenOut p request frames (α q).outcome o ∧
          ∀ v, (α q).outcome = .value v → v = .boolean !β) ps os))
  | [], [], _, _, _ => ⟨[], .ended, .inr ⟨by simp [readUntil], .nil⟩⟩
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
      have hj' : Meaning.Joins P σ β (t :: ts) (o :: os) := by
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
    List.Forall₂ (fun q o => WrittenOut p request frames (α q).outcome o ∧
      ∀ v, (α q).outcome = .value v → v = .boolean !β) ps os →
    (∃ r r' before after, ((ps.map α).filterMap Reading.why?).head? = some r ∧
      WrittenOut p request frames (.veto r) (.veto r') ∧ os = before ++ .veto r' :: after ∧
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
theorem junction_means {β : Bool} {ps : List Place} {ts : List (Meaning.Frame × Meaning.Term)}
    (hl : ps.length = ts.length)
    (h : ∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means p request frames P σ t.1 α q t.2)
    (hb : ∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) :
    ∃ os o, WrittenOut p request frames (junctionOf α β ps).outcome o ∧
      Meaning.Joins P σ β ts os ∧ Meaning.Junction β os o := by
  obtain ⟨os, hj, hos⟩ := join_means hl h hb
  simp only [junctionOf, junction]
  rcases hos with ⟨⟨a, ha, haa⟩, hm⟩ | ⟨h1, h2⟩
  · refine ⟨os, .value (.boolean β), ?_, hj, .absorbed hm⟩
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
    · refine ⟨_, .veto r', by rw [hr]; exact hw, hj, .veto ?_ rfl hbe⟩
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
    · exact ⟨os, .value (.boolean !β), by rw [hn]; exact .value .boolean, hj, .all hall⟩

/-- 7.6: a choice, its branches from last to first. -/
theorem choose_means {d : Place} {td : Meaning.Term} :
    ∀ {cs : List (Place × Place)} {ts : List (Meaning.Term × Meaning.Term)},
    cs.length = ts.length →
    (∀ (i : Nat) c t, cs[i]? = some c → ts[i]? = some t →
      ((c.1, true) ∈ chooseReads α cs (some d) true → Means p request frames P σ Φ α c.1 t.1 ∧
        ∀ v, (α c.1).outcome = .value v → ∃ b, v = .boolean b) ∧
      ((c.2, true) ∈ chooseReads α cs (some d) true → Means p request frames P σ Φ α c.2 t.2)) →
    ((d, true) ∈ chooseReads α cs (some d) true → Means p request frames P σ Φ α d td) →
    ∃ o, WrittenOut p request frames (choose α cs (some d)).outcome o ∧ Meaning.Chooses P σ Φ ts td o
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

/-- 7.10: the first element whose condition is true. -/
theorem find_means : ∀ {cs : List (Place × Place)}
    {ts : List (Meaning.Frame × Meaning.Term × Meaning.Thunk)}, cs.length = ts.length →
    (∀ (i : Nat) c t, cs[i]? = some c → ts[i]? = some t →
      ((c.1, true) ∈ chooseReads α cs none true → Means p request frames P σ t.1 α c.1 t.2.1 ∧
        ∀ v, (α c.1).outcome = .value v → ∃ b, v = .boolean b) ∧
      ((c.2, true) ∈ chooseReads α cs none true →
        ∃ o, WrittenOut p request frames (α c.2).outcome o ∧ Meaning.Forces P σ t.2.2 o)) →
    ∃ o, WrittenOut p request frames (choose α cs none).outcome o ∧ Meaning.Finds P σ ts o
  | [], [], _, _ => ⟨_, .computation .noMatch, .nowhere⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (c, b) :: cs, (Φc, tc, ℓ) :: ts, hl, h => by
    obtain ⟨hc, hbr⟩ := h 0 (c, b) (Φc, tc, ℓ) rfl rfl
    obtain ⟨⟨o, ho, he⟩, hbool⟩ := hc (by simp [chooseReads])
    simp only [choose, branch]
    cases hco : (α c).outcome with
    | veto r =>
      rw [hco] at ho
      have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
      obtain ⟨r', rfl⟩ := this
      refine ⟨.veto r', ?_, .stops he⟩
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
        refine ⟨o', ?_, .here he he'⟩
        split_ifs <;> simpa using ho'
      | false =>
        have hsub : ∀ x, (x, true) ∈ chooseReads α cs none true →
            (x, true) ∈ chooseReads α ((c, b) :: cs) none true := by
          intro x hx
          by_cases hs : (α c).Settled <;> simp [chooseReads, hco, hs, hx]
        obtain ⟨o', ho', he'⟩ := find_means (cs := cs) (ts := ts) (by simpa using hl)
          (fun i c' t' hc' ht' => by
            obtain ⟨h1, h2⟩ := h (i + 1) c' t' (by simpa using hc') (by simpa using ht')
            exact ⟨fun hm => h1 (hsub _ hm), fun hm => h2 (hsub _ hm)⟩)
        refine ⟨o', ?_, .later he he'⟩
        split_ifs <;> simpa using ho'

end Combinators

/-! ## Primitives -/

section Primitives

variable {p : Program} {request : Request} {frames : List Frame}

theorem fits_iff_meaning {q : ℚ} : Fits q ↔ Meaning.Fits q := by
  unfold Specification.Fits Specification.Within Meaning.Fits
  rw [show exactBits = Meaning.bits from rfl]

theorem amount_means {kind : Meaning.Amount} {q : ℚ} :
    WrittenValue p request frames (amount (writtenAmount kind) q) (Meaning.amount kind q) := by
  cases kind
  · exact .number
  · exact .ratio

theorem exact_means {kind : Meaning.Amount} {q : ℚ} :
    WrittenOut p request frames (Specification.exact (amount (writtenAmount kind)) q)
      (Meaning.exact kind q) := by
  unfold Specification.exact Meaning.exact
  by_cases h : Fits q
  · rw [ite_eq_left h, ite_eq_left (fits_iff_meaning.mp h)]
    exact .value amount_means
  · rw [ite_eq_right h, ite_eq_right fun h' => h (fits_iff_meaning.mpr h')]
    exact .computation .beyondExact

theorem divided_means {kind : Meaning.Amount} {q d : ℚ} :
    WrittenOut p request frames (Specification.divided (amount (writtenAmount kind)) q d)
      (Meaning.divided kind q d) := by
  unfold Specification.divided Meaning.divided
  split_ifs
  · exact .computation .divisionByZero
  · exact exact_means

theorem stepped_means {kind : Meaning.Amount} {round : ℚ → Int} {q s : ℚ} :
    WrittenOut p request frames (Specification.stepped (amount (writtenAmount kind)) round q s)
      (Meaning.stepped kind round q s) := by
  unfold Specification.stepped Meaning.stepped
  split_ifs
  · exact exact_means
  · exact .computation .stepNotPositive

theorem holds_means {b : Prop} [Decidable b] :
    WrittenOut p request frames (.value (.boolean (decide b))) (Meaning.holds b) := .value .boolean

theorem nearest_means : Specification.nearest = Meaning.nearest := rfl

/-- What an operator gives, where it gives something. -/
def SameOut (p : Program) (request : Request) (frames : List Frame) (a : Option Out)
    (b : Option Meaning.Outcome) : Prop :=
  match a, b with
  | some a, some b => WrittenOut p request frames a b
  | none, none => True
  | _, _ => False

/-- 8.2: the operators on two amounts of one kind. -/
theorem arithmetic_means {kind : Meaning.Amount} {op : Meaning.Operator} {a b : ℚ} :
    SameOut p request frames
      (Specification.arithmetic (amount (writtenAmount kind)) (writtenOperator op) a b)
      (Meaning.arithmetic kind op a b) := by
  cases op <;> simp only [writtenOperator, Specification.arithmetic, Meaning.arithmetic, SameOut] <;>
    first
    | exact exact_means
    | exact divided_means
    | exact stepped_means
    | exact holds_means

/-- 8.2: the operators on one amount. -/
theorem single_means {kind : Meaning.Amount} {op : Meaning.Operator} {a : ℚ} :
    SameOut p request frames
      (Specification.single (amount (writtenAmount kind)) (writtenOperator op) a)
      (Meaning.single kind op a) := by
  cases op <;> simp only [writtenOperator, Specification.single, Meaning.single, SameOut] <;>
    first
    | exact stepped_means
    | exact .value amount_means

/-- 7.10: two lists, one after the other. -/
theorem written_append {a b : List Thunk} {a' b' : List Meaning.Thunk}
    (h : WrittenValue p request frames (.list a) (.list a'))
    (h' : WrittenValue p request frames (.list b) (.list b')) :
    WrittenValue p request frames (.list (a ++ b)) (.list (a' ++ b')) := by
  cases h with
  | list hl he =>
    cases h' with
    | list hl' he' =>
      refine .list (by simp [hl, hl']) fun k e ℓ hk hℓ => ?_
      rcases Nat.lt_or_ge k a.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hk
        rw [List.getElem?_append_left (by omega)] at hℓ
        exact he k e ℓ hk hℓ
      · rw [List.getElem?_append_right hge] at hk
        rw [List.getElem?_append_right (by omega), ← hl] at hℓ
        exact he' _ e ℓ hk hℓ

theorem append_means {a b : List Thunk} {a' b' : List Meaning.Thunk}
    (hl : a.length = a'.length)
    (he : ∀ (k : Nat) e ℓ, a[k]? = some e → a'[k]? = some ℓ → WrittenThunk p request frames e ℓ)
    (hl' : b.length = b'.length)
    (he' : ∀ (k : Nat) e ℓ, b[k]? = some e → b'[k]? = some ℓ →
      WrittenThunk p request frames e ℓ) :
    WrittenOut p request frames (.value (.list (a ++ b))) (.value (.list (a' ++ b'))) :=
  .value (written_append (.list hl he) (.list hl' he'))

theorem top_means {a : List Thunk} {a' : List Meaning.Thunk} {q : ℚ} (hl : a.length = a'.length)
    (he : ∀ (k : Nat) e ℓ, a[k]? = some e → a'[k]? = some ℓ → WrittenThunk p request frames e ℓ) :
    WrittenOut p request frames (top a q) (Meaning.first a' q) := by
  unfold top Meaning.first
  split_ifs
  · refine .value (.list (by simp [hl]) fun k e ℓ hk hℓ => ?_)
    rw [List.getElem?_take] at hk hℓ
    split_ifs at hk hℓ with hlt
    exact he k e ℓ hk hℓ
  · exact .computation .countNotWhole

/-- The order of two values (3.4, 8.1). -/
theorem order_means {a b : Val} {a' b' : Meaning.Value} (h : WrittenValue p request frames a a')
    (h' : WrittenValue p request frames b b') : compareVals a b = Meaning.order a' b' := by
  cases h with
  | @date a =>
    cases h' with
    | @date b => simp only [compareVals, Meaning.order, point_means]
    | _ => rfl
  | @time a =>
    cases h' with
    | @time b =>
      by_cases ho : a.offset = b.offset
      · simp [compareVals, Meaning.order, timeOf, ho]
      · have hv : a.offset.val ≠ b.offset.val := fun hv => ho (IScalar.eq_of_val_eq hv)
        simp [compareVals, Meaning.order, timeOf, ho, hv]
    | _ => rfl
  | _ => cases h' <;> rfl

/-- The operators on two values by their order. -/
theorem ordered_means {op : Meaning.Operator} {o : Option Ordering} :
    SameOut p request frames (Specification.ordered (writtenOperator op) o)
      (Meaning.ordered op o) := by
  cases o <;> cases op <;> first
    | exact True.intro
    | exact .computation .noOrdering
    | exact .value .boolean

theorem ordered_dates {op : Meaning.Operator} {a b : math.calendar.Date}
    (ha : Calendar.ValidDate a) (hb : Calendar.ValidDate b) :
    SameOut p request frames
      (Specification.ordered (writtenOperator op) (compareVals (.date a) (.date b)))
      (Meaning.ordered op (Meaning.order (.date (dateOf a)) (.date (dateOf b)))) := by
  rw [← order_means (p := p) (request := request) (frames := frames) (.date ha) (.date hb)]
  exact ordered_means

theorem ordered_times {op : Meaning.Operator} {a b : math.calendar.Time} :
    SameOut p request frames
      (Specification.ordered (writtenOperator op) (compareVals (.time a) (.time b)))
      (Meaning.ordered op (Meaning.order (.time (timeOf a)) (.time (timeOf b)))) := by
  rw [← order_means (p := p) (request := request) (frames := frames) .time .time]
  exact ordered_means

/-- A value that is greater than another: the other is less. -/
theorem compare_reverse {a b : Val} (h : compareVals a b = some .gt) :
    compareVals b a = some .lt := by
  unfold compareVals at h ⊢
  split at h
  all_goals try (simp only [Option.some.injEq, compare_gt_iff_gt, compare_lt_iff_lt] at h ⊢; exact h)
  · split_ifs at h with ho
    simp only [Option.some.injEq, compare_gt_iff_gt] at h
    simp only [ho, ite_true, Option.some.injEq, compare_lt_iff_lt]
    exact h
  · cases h

/-- 7.12: the range of two ends, the lower first. -/
theorem ranged_means {a b : Val} {a' b' : Meaning.Value} (h : WrittenValue p request frames a a')
    (h' : WrittenValue p request frames b b') :
    SameOut p request frames (Specification.applyDates .Range [a, b])
      (some (Meaning.ranged a' b')) := by
  simp only [Specification.applyDates, Meaning.ranged, SameOut]
  rw [← order_means h h']
  cases hc : compareVals a b with
  | none => exact .computation .noOrdering
  | some o =>
    cases o
    · exact .value (.range h h' hc (by simp))
    · exact .value (.range h h' hc (by simp))
    · exact .value (.range h' h (compare_reverse hc) (by simp))

/-- 7.12: a value is in a range. -/
theorem member_means {a lo hi : Val} {a' lo' hi' : Meaning.Value}
    (h : WrittenValue p request frames a a') (hlo : WrittenValue p request frames lo lo')
    (hhi : WrittenValue p request frames hi hi') :
    SameOut p request frames (Specification.applyDates .Member [a, .range lo hi])
      (Meaning.applyDates .member [a', .range lo' hi']) := by
  simp only [Specification.applyDates, Meaning.applyDates, SameOut]
  rw [← order_means hlo h, ← order_means hhi h]
  generalize compareVals lo a = l
  generalize compareVals hi a = r
  cases l with
  | none => exact .computation .noOrdering
  | some l =>
    cases r with
    | none => exact .computation .noOrdering
    | some r => exact holds_means

theorem text_length_means {t : List U32} : SameOut p request frames
    (Specification.applyDates .TextLength [.text t])
    (Meaning.applyDates .textLength [.text (pointsOf t)]) := by
  simp only [Specification.applyDates, Meaning.applyDates, SameOut, pointsOf, List.length_map]
  exact .value .number

theorem text_is_means {a b : List U32} : SameOut p request frames
    (Specification.applyDates .Is [.text a, .text b])
    (Meaning.applyDates .is [.text (pointsOf a), .text (pointsOf b)]) := by
  simp only [Specification.applyDates, Meaning.applyDates, SameOut, Meaning.holds, points_means]
  exact .value .boolean

theorem time_is_means {a b : math.calendar.Time} : SameOut p request frames
    (Specification.applyDates .Is [.time a, .time b])
    (Meaning.applyDates .is [.time (timeOf a), .time (timeOf b)]) := by
  have hiff : (timeOf a = timeOf b) ↔ (a.offset = b.offset ∧ a.micros = b.micros) := by
    simp only [timeOf, Meaning.Time.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨IScalar.eq_of_val_eq h2, IScalar.eq_of_val_eq h1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
  simp only [Specification.applyDates, Meaning.applyDates, SameOut, Meaning.holds, hiff]
  exact .value .boolean

/-- The operators on two times. -/
theorem times_means {op : Meaning.Operator} {a b : math.calendar.Time} :
    SameOut p request frames (Specification.applyDates (writtenOperator op) [.time a, .time b])
      (Meaning.applyDates op [.time (timeOf a), .time (timeOf b)]) := by
  have hord := ordered_times (p := p) (request := request) (frames := frames) (op := op) (a := a)
    (b := b)
  cases op with
  | is => exact time_is_means
  | range => exact ranged_means .time .time
  | _ => exact hord

/-- 8.4: the operators on one date. -/
theorem date_means {op : Meaning.Operator} {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    SameOut p request frames (Specification.applyDates (writtenOperator op) [.date d])
      (Meaning.applyDates op [.date (dateOf d)]) := by
  cases op with
  | toTime => exact to_time_means hd
  | calendarYear =>
    obtain ⟨o, ho, hw⟩ := calendar_year_means (p := p) (request := request) (frames := frames) hd
    simp only [writtenOperator, Specification.applyDates, Meaning.applyDates, ho, SameOut]
    exact hw
  | calendarMonth =>
    obtain ⟨o, ho, hw⟩ := calendar_month_means (p := p) (request := request) (frames := frames) hd
    simp only [writtenOperator, Specification.applyDates, Meaning.applyDates, ho, SameOut]
    exact hw
  | calendarWeek =>
    obtain ⟨o, ho, hw⟩ := calendar_week_means (p := p) (request := request) (frames := frames) hd
    simp only [writtenOperator, Specification.applyDates, Meaning.applyDates, ho, SameOut]
    exact hw
  | _ => exact True.intro

/-- 8.4: from one date to another. -/
theorem spans_means {op : Meaning.Operator} {a b : Val} {a' b' : Meaning.Value}
    (h : WrittenValue p request frames a a') (h' : WrittenValue p request frames b b')
    {o : Ordering} (ho : compareVals a b = some o) (hgt : o ≠ .gt) :
    SameOut p request frames (Specification.applyDates (writtenOperator op) [.range a b])
      (Meaning.applyDates op [.range a' b']) := by
  cases op with
  | lower => exact .value h
  | upper => exact .value h'
  | spanDuration =>
    cases h with
    | @date a =>
      cases h' with
      | @date b =>
        simp only [writtenOperator, Specification.applyDates, Meaning.applyDates, SameOut,
          span_duration_means]
        exact .value .number
      | _ => exact True.intro
    | _ => cases h' <;> exact True.intro
  | spanCalendar =>
    cases h with
    | @date a ha =>
      cases h' with
      | @date b hb =>
        have hab : Calendar.instant a ≤ Calendar.instant b := by
          simp only [compareVals, Option.some.injEq] at ho
          rw [← ho, ne_eq, compare_gt_iff_gt] at hgt
          omega
        simp only [writtenOperator, Specification.applyDates, Meaning.applyDates, SameOut,
          span_calendar_means ha hb hab, Option.map_some]
        exact .value .number
      | _ => exact True.intro
    | _ => cases h' <;> exact True.intro
  | _ => exact True.intro

/-- The operators on texts, dates, times and ranges. -/
theorem dates_means {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    SameOut p request frames (Specification.applyDates (writtenOperator op) vs)
      (Meaning.applyDates op ws) := by
  cases h with
  | nil => cases op <;> exact True.intro
  | cons h1 h =>
    cases h with
    | nil =>
      cases h1 with
      | text => cases op <;> first | exact True.intro | exact text_length_means
      | date hd => exact date_means hd
      | range ha hb ho hgt => exact spans_means ha hb ho hgt
      | _ => cases op <;> exact True.intro
    | cons h2 h =>
      cases h with
      | nil =>
        have htimes := fun a b => times_means (p := p) (request := request) (frames := frames)
          (op := op) (a := a) (b := b)
        cases op with
        | range =>
          simp only [Meaning.applyDates]
          exact ranged_means h1 h2
        | member =>
          cases h2 with
          | range hlo hhi => exact member_means h1 hlo hhi
          | _ => cases h1 <;> first | exact True.intro | exact htimes _ _
        | is =>
          cases h1 with
          | text =>
            cases h2 with
            | text => exact text_is_means
            | _ => exact True.intro
          | date hd =>
            cases h2 with
            | date hd' => exact ordered_dates (op := .is) hd hd'
            | _ => exact True.intro
          | time =>
            cases h2 with
            | time => exact htimes _ _
            | _ => exact True.intro
          | _ => cases h2 <;> exact True.intro
        | shiftDuration =>
          cases h1 with
          | date hd =>
            cases h2 with
            | number => exact shift_duration_means
            | _ => exact True.intro
          | _ => cases h2 <;> first | exact True.intro | exact htimes _ _
        | shiftCalendar =>
          cases h1 with
          | date hd =>
            cases h2 with
            | number => exact shift_calendar_means hd
            | _ => exact True.intro
          | _ => cases h2 <;> first | exact True.intro | exact htimes _ _
        | less =>
          cases h1 with
          | date hd =>
            cases h2 with
            | date hd' => exact ordered_dates (op := .less) hd hd'
            | _ => exact True.intro
          | time =>
            cases h2 with
            | time => exact htimes _ _
            | _ => exact True.intro
          | _ => cases h2 <;> exact True.intro
        | atMost =>
          cases h1 with
          | date hd =>
            cases h2 with
            | date hd' => exact ordered_dates (op := .atMost) hd hd'
            | _ => exact True.intro
          | time =>
            cases h2 with
            | time => exact htimes _ _
            | _ => exact True.intro
          | _ => cases h2 <;> exact True.intro
        | greater =>
          cases h1 with
          | date hd =>
            cases h2 with
            | date hd' => exact ordered_dates (op := .greater) hd hd'
            | _ => exact True.intro
          | time =>
            cases h2 with
            | time => exact htimes _ _
            | _ => exact True.intro
          | _ => cases h2 <;> exact True.intro
        | atLeast =>
          cases h1 with
          | date hd =>
            cases h2 with
            | date hd' => exact ordered_dates (op := .atLeast) hd hd'
            | _ => exact True.intro
          | time =>
            cases h2 with
            | time => exact htimes _ _
            | _ => exact True.intro
          | _ => cases h2 <;> exact True.intro
        | spanDuration =>
          cases h1 with
          | range =>
            simp [writtenOperator, Specification.applyDates, Meaning.applyDates, SameOut]
          | _ => cases h2 <;> first | exact True.intro | exact htimes _ _
        | spanCalendar =>
          cases h1 with
          | range =>
            simp [writtenOperator, Specification.applyDates, Meaning.applyDates, SameOut]
          | _ => cases h2 <;> first | exact True.intro | exact htimes _ _
        | _ => cases h1 <;> cases h2 <;> first | exact True.intro | exact htimes _ _
      | cons h3 h =>
        cases op <;> simp [writtenOperator, Specification.applyDates, Meaning.applyDates, SameOut]

/-- 8.2: the other operators. -/
theorem plain_means {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    SameOut p request frames (Specification.applyPlain (writtenOperator op) vs)
      (Meaning.applyPlain op ws) := by
  cases h with
  | nil => cases op <;> exact True.intro
  | cons h1 h =>
    cases h with
    | nil =>
      cases h1 with
      | @number a =>
        have := single_means (p := p) (request := request) (frames := frames) (kind := .number)
          (op := op) (a := a)
        cases op <;> first | exact this | exact .value .ratio
      | @ratio a =>
        have := single_means (p := p) (request := request) (frames := frames) (kind := .ratio)
          (op := op) (a := a)
        cases op <;> first | exact this | exact .value .number
      | boolean => cases op <;> first | exact True.intro | exact .value .boolean
      | _ => cases op <;> exact True.intro
    | cons h2 h =>
      cases h with
      | nil =>
        cases h1 with
        | @number a =>
          cases h2 with
          | @number b =>
            have := arithmetic_means (p := p) (request := request) (frames := frames)
              (kind := .number) (op := op) (a := a) (b := b)
            cases op <;> first
              | exact this
              | exact exact_means (kind := .number)
              | exact divided_means (kind := .number)
          | @ratio b =>
            cases op <;> first
              | exact True.intro
              | exact exact_means (kind := .number)
              | exact divided_means (kind := .number)
          | _ => cases op <;> exact True.intro
        | @ratio a =>
          cases h2 with
          | @number b =>
            cases op <;> first
              | exact True.intro
              | exact exact_means (kind := .number)
              | exact divided_means (kind := .ratio)
          | @ratio b =>
            have := arithmetic_means (p := p) (request := request) (frames := frames)
              (kind := .ratio) (op := op) (a := a) (b := b)
            cases op <;> first
              | exact this
              | exact exact_means (kind := .ratio)
              | exact divided_means (kind := .ratio)
          | _ => cases op <;> exact True.intro
        | @boolean a =>
          cases h2 with
          | @boolean b =>
            cases op <;> first
              | exact True.intro
              | (cases a <;> cases b <;> exact .value .boolean)
          | _ => cases op <;> exact True.intro
        | list hl he =>
          cases h2 with
          | number => cases op <;> first | exact True.intro | exact top_means hl he
          | list hl' he' => cases op <;> first | exact True.intro | exact append_means hl he hl' he'
          | _ => cases op <;> exact True.intro
        | _ => cases h2 <;> cases op <;> exact True.intro
      | cons h3 h =>
        cases op <;> simp [writtenOperator, Specification.applyPlain, Meaning.applyPlain, SameOut]

theorem same_or {a b : Option Out} {a' b' : Option Meaning.Outcome}
    (h : SameOut p request frames a a') (h' : SameOut p request frames b b') :
    SameOut p request frames (a.or b) (a'.or b') := by
  cases a <;> cases a'
  · exact h'
  · exact absurd h id
  · exact absurd h id
  · exact h

/-- 8.2: a primitive on written values, with what the approximate functions are written for. -/
theorem apply_written {op : Meaning.Operator} {vs : List Val}
    {ws : List Meaning.Value} (h : List.Forall₂ (WrittenValue p request frames) vs ws)
    (happ : SameOut p request frames (approximates (writtenOperator op) vs)
      (Meaning.applyApproximate precision op ws))
    (hne : (Specification.apply (writtenOperator op) vs).getD (.veto (.missing ∅)) ≠
      .veto (.missing ∅)) :
    ∃ o, Meaning.apply precision op ws = some o ∧ WrittenOut p request frames
      ((Specification.apply (writtenOperator op) vs).getD (.veto (.missing ∅))) o := by
  have halike : SameOut p request frames (Specification.apply (writtenOperator op) vs)
      (Meaning.apply precision op ws) := by
    unfold Specification.apply Meaning.apply
    exact same_or (same_or happ (same_or (dates_means h) (plain_means h))) (indices_means h)
  cases ha : Specification.apply (writtenOperator op) vs with
  | none => rw [ha] at hne; exact absurd rfl hne
  | some out =>
    rw [ha] at halike
    cases hb : Meaning.apply precision op ws with
    | none => rw [hb] at halike; exact absurd halike id
    | some o =>
      rw [hb] at halike
      exact ⟨o, rfl, halike⟩

/-- The amount of a number, a ratio or a measure is within the limit. -/
def AmountFits : Val → Prop
  | .number q => Fits q
  | .ratio q => Fits q
  | .measure q _ _ => Fits q
  | _ => True

theorem amounts_fit {vs : List Val} (h : ∀ v ∈ vs, AmountFits v) (q : ℚ)
    (hq : .number q ∈ vs ∨ .ratio q ∈ vs) : Fits q := by
  rcases hq with hq | hq
  · exact h _ hq
  · exact h _ hq

theorem bases_fit {vs : List Val} (h : ∀ v ∈ vs, AmountFits v) :
    ∀ v ∈ vs.map Specification.base, AmountFits v := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have := h w hw
  cases w <;> exact this

theorem base_means {v : Val} {w : Meaning.Value} (h : WrittenValue p request frames v w) :
    WrittenValue p request frames (Specification.base v) (Meaning.base w) := by
  cases h with
  | measure => exact .number
  | owned _ => exact .number
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | instance' hi => exact .instance' hi
  | text => exact .text
  | date hd => exact .date hd
  | time => exact .time
  | range ha hb ho hgt => exact .range ha hb ho hgt
  | index hl hk hi => exact .index hl hk hi
  | list hl he => exact .list hl he

theorem bases_means {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    List.Forall₂ (WrittenValue p request frames) (vs.map Specification.base)
      (ws.map Meaning.base) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (h.imp fun _ _ => base_means))

/-- 7.11: a primitive on the bases of written values, whose amounts are within the limit. -/
theorem apply_means {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) (hfits : ∀ v ∈ vs, AmountFits v)
    (hne : applyBases (writtenOperator op) vs ≠ .veto (.missing ∅)) :
    ∃ o, Meaning.applied precision op ws = some o ∧
      WrittenOut p request frames (applyBases (writtenOperator op) vs) o := by
  obtain ⟨vs', ws', hall, hfits', hb, hb'⟩ : ∃ vs' ws',
      List.Forall₂ (WrittenValue p request frames) vs' ws' ∧ (∀ v ∈ vs', AmountFits v) ∧
      applyBases (writtenOperator op) vs =
        (Specification.apply (writtenOperator op) vs').getD (.veto (.missing ∅)) ∧
      Meaning.applied precision op ws = Meaning.apply precision op ws' := by
    cases op with
    | range => exact ⟨vs, ws, h, hfits, by simp [applyBases, writtenOperator], rfl⟩
    | member => exact ⟨vs, ws, h, hfits, by simp [applyBases, writtenOperator], rfl⟩
    | _ =>
      exact ⟨_, _, bases_means h, bases_fit hfits, by simp [applyBases, writtenOperator], rfl⟩
  rw [hb] at hne ⊢
  rw [hb']
  exact apply_written hall (approximates_means hall (amounts_fit hfits')) hne

/-- 7.11: a number as a measure. -/
theorem measured_means {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request frames (.measure q F owner) (.measure q F.val w))
    {out : Out} {o : Meaning.Outcome} (h : WrittenOut p request frames out o)
    (hne : Specification.measured F owner out ≠ .veto (.missing ∅)) :
    ∃ o', Meaning.measured F.val w (some o) = some o' ∧
      WrittenOut p request frames (Specification.measured F owner out) o' := by
  cases h with
  | value hv =>
    cases hv with
    | number => exact ⟨_, rfl, .value (hw _)⟩
    | _ => exact absurd rfl hne
  | missing hk => exact ⟨_, rfl, .missing hk⟩
  | computation hc => exact ⟨_, rfl, .computation hc⟩
  | invalidData hk => exact ⟨_, rfl, .invalidData hk⟩
  | user => exact ⟨_, rfl, .user⟩

/-! ## Lists -/

/-- A key and an element of a list, as they are written. -/
def WrittenPair (p : Program) (request : Request) (frames : List Frame) (x : Val × Thunk)
    (y : Meaning.Value × Meaning.Thunk) : Prop :=
  WrittenValue p request frames x.1 y.1 ∧ WrittenThunk p request frames x.2 y.2

theorem insert_means {descending : Bool} {x : Val × Thunk} {x' : Meaning.Value × Meaning.Thunk}
    (hx : WrittenPair p request frames x x') : ∀ {ys : List (Val × Thunk)}
    {ys' : List (Meaning.Value × Meaning.Thunk)},
    List.Forall₂ (WrittenPair p request frames) ys ys' →
    List.Forall₂ (WrittenPair p request frames) (insertElement descending x ys)
      (Meaning.insert descending x' ys')
  | [], [], _ => .cons hx .nil
  | y :: ys, y' :: ys', .cons hy hrest => by
    unfold insertElement Meaning.insert
    rw [order_means hx.1 hy.1]
    split_ifs
    all_goals first
      | exact .cons hx (.cons hy hrest)
      | exact .cons hy (insert_means hx hrest)

theorem sorted_fold {descending : Bool} : ∀ {xs : List (Val × Thunk)}
    {xs' : List (Meaning.Value × Meaning.Thunk)} {s : List (Val × Thunk)}
    {s' : List (Meaning.Value × Meaning.Thunk)},
    List.Forall₂ (WrittenPair p request frames) xs xs' →
    List.Forall₂ (WrittenPair p request frames) s s' →
    List.Forall₂ (WrittenPair p request frames)
      (xs.foldl (fun s x => insertElement descending x s) s)
      (xs'.foldl (fun s x => Meaning.insert descending x s) s')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, .cons hx hrest, h => by
    simp only [List.foldl_cons]
    exact sorted_fold hrest (insert_means hx h)

/-- The elements of two lists that are written, as a relation. -/
theorem list_forall {es : List Thunk} {ls : List Meaning.Thunk}
    (h : WrittenValue p request frames (.list es) (.list ls)) :
    List.Forall₂ (WrittenThunk p request frames) es ls := by
  cases h with
  | list hl he =>
    refine List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 => ?_⟩
    exact he i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)

theorem forall_list {es : List Thunk} {ls : List Meaning.Thunk}
    (h : List.Forall₂ (WrittenThunk p request frames) es ls) :
    WrittenValue p request frames (.list es) (.list ls) := by
  obtain ⟨hl, hget⟩ := List.forall₂_iff_get.mp h
  refine .list hl fun k e ℓ hk hℓ => ?_
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hℓ
  exact hget k h1 h2

theorem forall_zip {A B C D : Type} {R : A → C → Prop} {S : B → D → Prop} : ∀ {as' : List A}
    {cs : List C} {bs : List B} {ds : List D}, List.Forall₂ R as' cs → List.Forall₂ S bs ds →
    List.Forall₂ (fun x y => R x.1 y.1 ∧ S x.2 y.2) (as'.zip bs) (cs.zip ds)
  | [], [], _, _, _, _ => by simp
  | _ :: _, _ :: _, [], [], _, _ => by simp
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h3 h4 => .cons ⟨h1, h3⟩ (forall_zip h2 h4)

theorem sort_means {descending : Bool} {es : List Thunk} {ls : List Meaning.Thunk} {vs : List Val}
    {ws : List Meaning.Value} (hl : WrittenValue p request frames (.list es) (.list ls))
    (hv : List.Forall₂ (WrittenValue p request frames) vs ws) :
    WrittenOut p request frames (sortOut descending es vs) (Meaning.sorted descending ls ws) := by
  have hiff : (∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none) ↔
      ∃ a ∈ ws, ∃ b ∈ ws, Meaning.order a b = none := by
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hv
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨_, List.getElem_mem (by omega : i < ws.length), _,
        List.getElem_mem (by omega : j < ws.length), ?_⟩
      have := order_means (hget i hi (by omega)) (hget j hj (by omega))
      simp only [List.get_eq_getElem] at this
      rw [← this]
      exact hab
    · rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨_, List.getElem_mem (by omega : i < vs.length), _,
        List.getElem_mem (by omega : j < vs.length), ?_⟩
      have := order_means (hget i (by omega) hi) (hget j (by omega) hj)
      simp only [List.get_eq_getElem] at this
      rw [this]
      exact hab
  unfold sortOut Meaning.sorted
  by_cases h : ∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    exact .computation .noOrdering
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
    refine .value (forall_list ?_)
    unfold sortElements
    have := sorted_fold (descending := descending) (forall_zip hv (list_forall hl)) .nil
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (this.imp fun _ _ hxy => hxy.2))

theorem kept_means : ∀ {vs : List Val} {ws : List Meaning.Value} {es : List Thunk}
    {ls : List Meaning.Thunk}, List.Forall₂ (WrittenValue p request frames) vs ws →
    List.Forall₂ (WrittenThunk p request frames) es ls →
    List.Forall₂ (WrittenThunk p request frames) (keepElements es vs) (Meaning.kept ls ws)
  | [], [], _, _, _, _ => by simp [keepElements, Meaning.kept]
  | v :: vs, w :: ws, [], [], .cons hv hrest, _ => by
    have := kept_means hrest (.nil : List.Forall₂ (WrittenThunk p request frames) [] [])
    cases hv with
    | @boolean b => cases b <;> simpa [keepElements, Meaning.kept] using this
    | _ => simpa [keepElements, Meaning.kept] using this
  | v :: vs, w :: ws, e :: es, ℓ :: ls, .cons hv hrest, .cons he hes => by
    have := kept_means hrest hes
    cases hv with
    | @boolean b =>
      cases b
      · simpa [keepElements, Meaning.kept] using this
      · simp only [keepElements, Meaning.kept, List.zip_cons_cons] at this ⊢
        simpa using List.Forall₂.cons he this
    | _ => simpa [keepElements, Meaning.kept] using this

theorem fold_means {op : Meaning.Operator} (hop : op = .add ∨ op = .multiply) : ∀ {vs : List Val}
    {ws : List Meaning.Value} {a : Val} {a' : Meaning.Value},
    List.Forall₂ (WrittenValue p request frames) vs ws → WrittenValue p request frames a a' →
    foldOut (writtenOperator op) a vs ≠ .veto (.missing ∅) →
    ∃ o, Meaning.fold precision op a' ws = some o ∧
      WrittenOut p request frames (foldOut (writtenOperator op) a vs) o
  | [], [], a, a', _, ha, _ => ⟨_, rfl, .value ha⟩
  | v :: vs, w :: ws, a, a', .cons hv hrest, ha, hne => by
    have hveto : ∀ (vs : List Val) (r : Why),
        vs.foldl (foldStep (writtenOperator op)) (.veto r) = Out.veto r := by
      intro vs r
      induction vs with
      | nil => rfl
      | cons _ _ ih => exact ih
    have hstep : foldOut (writtenOperator op) a (v :: vs) =
        match (Specification.apply (writtenOperator op) [a, v]).getD (.veto (.missing ∅)) with
        | .value b => foldOut (writtenOperator op) b vs
        | .veto r => .veto r := by
      rw [foldOut_eq, List.foldl_cons]
      change vs.foldl _ ((Specification.apply (writtenOperator op) [a, v]).getD _) = _
      cases (Specification.apply (writtenOperator op) [a, v]).getD (.veto (.missing ∅)) with
      | value b => exact (foldOut_eq _ _ _).symm
      | veto r => exact hveto vs r
    rw [hstep] at hne ⊢
    obtain ⟨o, ho, hwo⟩ := apply_written (op := op) (.cons ha (.cons hv .nil)) (by
      rcases hop with rfl | rfl <;> exact True.intro) (by
      intro hm
      rw [hm] at hne
      exact hne rfl)
    unfold Meaning.fold
    rw [ho]
    generalize (Specification.apply (writtenOperator op) [a, v]).getD (.veto (.missing ∅)) = out
      at hwo hne ⊢
    cases hwo with
    | value hb => exact fold_means hop hrest hb hne
    | missing hk => exact ⟨_, rfl, .missing hk⟩
    | computation hc => exact ⟨_, rfl, .computation hc⟩
    | invalidData hk => exact ⟨_, rfl, .invalidData hk⟩
    | user => exact ⟨_, rfl, .user⟩

/-! ## Measures -/

theorem inUnit_means {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request frames (.measure q F owner) (.measure q F.val w)) {n s : ℚ} :
    WrittenOut p request frames (Specification.inUnit F owner n s)
      (Meaning.inUnit F.val w n s) := by
  unfold Specification.inUnit Meaning.inUnit
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases h : Fits (n * s)
    · rw [ite_eq_left h, ite_eq_left (fits_iff_meaning.mp h)]
      exact .value (hw _)
    · rw [ite_eq_right h, ite_eq_right fun h' => h (fits_iff_meaning.mpr h')]
      exact .computation .beyondExact
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact .computation .scaleNotPositive

theorem magnitudeIn_means {q s : ℚ} : WrittenOut p request frames
    (Specification.magnitudeIn q s) (Meaning.magnitudeIn q s) := by
  unfold Specification.magnitudeIn Meaning.magnitudeIn
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases h : Fits (q / s)
    · rw [ite_eq_left h, ite_eq_left (fits_iff_meaning.mp h)]
      exact .value .number
    · rw [ite_eq_right h, ite_eq_right fun h' => h (fits_iff_meaning.mpr h')]
      exact .computation .beyondExact
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact .computation .scaleNotPositive

/-- The offset of a representable date is one. -/
theorem offset_valid {d : math.calendar.Date} (h : Calendar.ValidDate d) :
    Calendar.ValidOffset (offsetOf d).val := by
  cases d <;> exact h.offset

/-- 7.8: the range of two ends, or the first veto. -/
theorem range_out_means {a b : Out} {a' b' : Meaning.Outcome} (h : WrittenOut p request frames a a')
    (h' : WrittenOut p request frames b b') :
    WrittenOut p request frames (Specification.rangeOut a b) (Meaning.rangeOut a' b') := by
  cases h with
  | value ha =>
    cases h' with
    | value hb =>
      have := ranged_means ha hb
      simp only [Specification.applyDates, SameOut] at this
      simp only [Specification.rangeOut, Meaning.rangeOut, Specification.applyDates,
        Option.getD_some]
      exact this
    | missing hk => exact .missing hk
    | computation hc => exact .computation hc
    | invalidData hk => exact .invalidData hk
    | user => exact .user
  | missing hk => exact .missing hk
  | computation hc => exact .computation hc
  | invalidData hk => exact .invalidData hk
  | user => exact .user

/-- 7.8: an end of a range of a request value. -/
theorem end_means {m : Prop} {reader : Reader} {offset : Int} {w : Option Meaning.Instance}
    {scale : Nat → ℚ} (ho : reader.offset.val = offset)
    (hv : Calendar.ValidOffset reader.offset.val)
    (hw : ∀ q, WrittenValue p request frames (.measure q reader.family reader.owner)
      (.measure q reader.family.val w))
    (hs : ∀ u, reader.scale u = scale u.val) {i : GivenEnd} {v : Meaning.GivenItem}
    (h : WrittenEnd m i v) : WrittenOut p request frames (givenEnd reader i)
      (Meaning.itemOut offset reader.family.val w scale v) := by
  subst ho
  cases h with
  | number => exact .value .number
  | ratio => exact .value .ratio
  | date hd =>
    simp only [givenEnd, Meaning.itemOut, ← placed_date_means]
    exact .value (.date (placedDate_valid hd hv))
  | time =>
    simp only [givenEnd, Meaning.itemOut, ← placed_time_means]
    exact .value .time
  | magnitude _ =>
    simp only [givenEnd, Meaning.itemOut, hs]
    exact inUnit_means hw

/-- 7.8: a request value that is no list. -/
theorem item_means {m : Prop} {reader : Reader} {offset : Int} {w : Option Meaning.Instance}
    {scale : Nat → ℚ} (ho : reader.offset.val = offset)
    (hv : Calendar.ValidOffset reader.offset.val)
    (hw : ∀ q, WrittenValue p request frames (.measure q reader.family reader.owner)
      (.measure q reader.family.val w))
    (hs : ∀ u, reader.scale u = scale u.val) {i : GivenItem} {v : Meaning.GivenItem}
    (h : WrittenItem m i v) : WrittenOut p request frames (givenItem reader i)
      (Meaning.itemOut offset reader.family.val w scale v) := by
  cases h with
  | boolean => exact .value .boolean
  | number => exact .value .number
  | ratio => exact .value .ratio
  | text => exact .value .text
  | date hd =>
    subst ho
    simp only [givenItem, Meaning.itemOut, ← placed_date_means]
    exact .value (.date (placedDate_valid hd hv))
  | time =>
    subst ho
    simp only [givenItem, Meaning.itemOut, ← placed_time_means]
    exact .value .time
  | magnitude _ =>
    simp only [givenItem, Meaning.itemOut, hs]
    exact inUnit_means hw
  | range ha hb =>
    simp only [givenItem, Meaning.itemOut]
    exact range_out_means (end_means ho hv hw hs ha) (end_means ho hv hw hs hb)

theorem listOut_cons (o : Out) (os : List Out) : listOut (o :: os) = match o with
    | .veto r => .veto r
    | .value v => match listOut os with
      | .value (.list es) => .value (.list (.ready v :: es))
      | out => out := by
  cases o with
  | veto r => simp [listOut]
  | value v =>
    simp only [listOut, List.findSome?_cons, List.filterMap_cons]
    split <;> rfl

theorem list_out_means : ∀ {outs : List Out} {os : List Meaning.Outcome},
    List.Forall₂ (WrittenOut p request frames) outs os →
    WrittenOut p request frames (listOut outs) (Meaning.listOf os)
  | [], [], _ => .value (.list rfl (by simp))
  | out :: outs, o :: os, .cons ho hrest => by
    have ih := list_out_means hrest
    rw [listOut_cons]
    unfold Meaning.listOf
    cases ho with
    | value hv =>
      simp only
      generalize listOut outs = a at ih
      generalize Meaning.listOf os = b at ih
      cases ih with
      | value hl =>
        cases hl with
        | list hll hle =>
          refine .value (.list (by simp [hll]) fun k e ℓ hk hℓ => ?_)
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hℓ
            subst hk hℓ
            exact .ready hv
          | succ k => exact hle k e ℓ (by simpa using hk) (by simpa using hℓ)
        | boolean => exact .value .boolean
        | number => exact .value .number
        | ratio => exact .value .ratio
        | measure => exact .value .measure
        | owned hi => exact .value (.owned hi)
        | instance' hi => exact .value (.instance' hi)
        | text => exact .value .text
        | date hd => exact .value (.date hd)
        | time => exact .value .time
        | range ha hb ho hgt => exact .value (.range ha hb ho hgt)
        | index hil hik hii => exact .value (.index hil hik hii)
      | missing hk => exact .missing hk
      | computation hc => exact .computation hc
      | invalidData hk => exact .invalidData hk
      | user => exact .user
    | missing hk => exact .missing hk
    | computation hc => exact .computation hc
    | invalidData hk => exact .invalidData hk
    | user => exact .user

/-- 7.8: a request value. -/
theorem given_out_means {m : Prop} {reader : Reader} {offset : Int} {w : Option Meaning.Instance}
    {scale : Nat → ℚ} (ho : reader.offset.val = offset)
    (hv : Calendar.ValidOffset reader.offset.val)
    (hw : ∀ q, WrittenValue p request frames (.measure q reader.family reader.owner)
      (.measure q reader.family.val w))
    (hs : ∀ u, reader.scale u = scale u.val) {g : Given} {v : Meaning.Given}
    (h : WrittenGiven m g v) (hr : ∀ ns, g ≠ .Rows ns) :
    ∃ o, Meaning.givenOut offset reader.family.val w scale v = some o ∧
      WrittenOut p request frames (givenOut reader g) o := by
  cases h with
  | item hi => exact ⟨_, rfl, item_means ho hv hw hs hi⟩
  | list hall =>
    refine ⟨_, rfl, list_out_means ?_⟩
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (hall.imp fun _ _ => item_means ho hv hw hs))
  | rows => exact absurd rfl (hr _)

theorem end_units {m : Prop} {i : GivenEnd} {v : Meaning.GivenItem} (h : WrittenEnd m i v) :
    (endUnits i).map (·.val) = v.units := by
  cases h <;> rfl

theorem item_units {m : Prop} {i : GivenItem} {v : Meaning.GivenItem} (h : WrittenItem m i v) :
    (itemUnits i).map (·.val) = v.units := by
  cases h with
  | range ha hb =>
    simp only [itemUnits, Meaning.GivenItem.units, List.map_append, end_units ha, end_units hb]
  | _ => rfl

theorem units_means {m : Prop} {g : Given} {v : Meaning.Given} (h : WrittenGiven m g v) :
    (givenUnits g).map (·.val) = v.units := by
  cases h with
  | item hi => exact item_units hi
  | @list is vs hall =>
    have hgen : ∀ {is : List GivenItem} {vs : List Meaning.GivenItem},
        List.Forall₂ (WrittenItem m) is vs →
        (is.flatMap itemUnits).map (·.val) = vs.flatMap Meaning.GivenItem.units := by
      intro is vs hall
      induction hall with
      | nil => rfl
      | cons hi _ ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, item_units hi]
    exact hgen hall
  | rows => rfl

theorem item_no_units {m : Prop} (hm : ¬ m) {i : GivenItem} {v : Meaning.GivenItem}
    (h : WrittenItem m i v) : v.units = [] := by
  have hend : ∀ {i v}, WrittenEnd m i v → v.units = [] := by
    intro i v h
    cases h with
    | magnitude h => exact absurd h hm
    | _ => rfl
  cases h with
  | magnitude h => exact absurd h hm
  | range ha hb => simp only [Meaning.GivenItem.units, hend ha, hend hb, List.append_nil]
  | _ => rfl

/-- 7.8: a request value that is of no measures is in no units. -/
theorem no_units {m : Prop} (hm : ¬ m) {g : Given} {v : Meaning.Given} (h : WrittenGiven m g v) :
    v.units = [] := by
  cases h with
  | item hi => exact item_no_units hm hi
  | @list is vs hall =>
    have hgen : ∀ {is : List GivenItem} {vs : List Meaning.GivenItem},
        List.Forall₂ (WrittenItem m) is vs → vs.flatMap Meaning.GivenItem.units = [] := by
      intro is vs hall
      induction hall with
      | nil => rfl
      | cons hi _ ih => rw [List.flatMap_cons, ih, item_no_units hm hi, List.append_nil]
    exact hgen hall
  | rows => rfl

/-- The frame of an element is written for that of its operator, with a variable more. -/
theorem written_extend {φ k : Usize} {Φ : Meaning.Frame} {frame f : Frame} {scope : Scope}
    {d d' e : Usize} {b : Bound} {ℓ : Meaning.Thunk}
    (hΦ : WrittenFrame p request frames φ Φ) (hframe : frames[φ.val]? = some frame)
    (hs : scopeAt p frame = some scope) (hd : definitionOf scope = some d)
    (hroot : ∀ root, frames[(0#usize : Usize).val]? = some root → scopeAt p root = some .Root)
    (hf : frames[k.val]? = some f) (hfs : scopeAt p f = some (.Body e d'))
    (hfi : f.instance = frame.instance) (hfimp : f.implicits.val = frame.implicits.val)
    (hfv : f.variables.val = frame.variables.val ++ [b])
    (hb : WrittenThunk p request frames (bound b) ℓ) :
    WrittenFrame p request frames k (Φ.extend ℓ) := by
  have hthunk : ∀ {ρ : List Meaning.Thunk}, frame.variables.val.length = ρ.length →
      (∀ (n : Nat) y ℓ', frame.variables.val[n]? = some y → ρ[n]? = some ℓ' →
        WrittenThunk p request frames (bound y) ℓ') →
      ∀ (n : Nat) y ℓ', f.variables.val[n]? = some y → (ρ ++ [ℓ])[n]? = some ℓ' →
        WrittenThunk p request frames (bound y) ℓ' := by
    intro ρ hlen hvars n y ℓ' hy hℓ'
    rw [hfv] at hy
    rcases Nat.lt_or_ge n frame.variables.val.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hy
      rw [List.getElem?_append_left (by omega)] at hℓ'
      exact hvars n y ℓ' hy hℓ'
    · rw [List.getElem?_append_right hge] at hy
      rw [List.getElem?_append_right (by omega), ← hlen] at hℓ'
      have h0 : n - frame.variables.val.length = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        simp [hm] at hy
      rw [h0] at hy hℓ'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy hℓ'
      subst hy hℓ'
      exact hb
  cases hΦ with
  | top =>
    rw [hroot frame hframe] at hs
    obtain rfl := Option.some.inj hs
    simp [definitionOf] at hd
  | mk hf' _ _ hin' himp hi hlen hvars =>
    rw [hframe] at hf'
    obtain rfl := Option.some.inj hf'
    exact .mk hf hfs rfl (by rw [hfi]; exact hin') (by rw [hfimp]; exact himp)
      (by rw [hfi]; exact hi) (by simp [hfv, hlen]) (hthunk hlen hvars)
  | provider hf' _ _ hk' hown hos himp hi hlen hvars =>
    rw [hframe] at hf'
    obtain rfl := Option.some.inj hf'
    exact .provider hf hfs rfl (by rw [hfi]; exact hk') hown hos (by rw [hfimp]; exact himp)
      (by rw [hfi]; exact hi) (by simp [hfv, hlen]) (hthunk hlen hvars)

end Primitives

/-! ## Entries -/

section Entries

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}
  {P : Meaning.Program} {σ : Meaning.Request}

/-- 7.2: the instant of the request is representable. -/
theorem AnswerOf.instant_valid (h : AnswerOf p limits request answer) :
    Calendar.ValidDate request.instant := by
  obtain ⟨plan, owners, t, -, -, hs, -⟩ := h.table
  exact hs.instant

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

/-- The amounts among the values of places are within the limit. -/
theorem amount_fits (h : AnswerOf p limits request answer) {q : Place} {v : Val}
    (hv : (analysisAt answer.entries.val q).outcome = .value v) : AmountFits v := by
  unfold analysisAt at hv
  cases hfind : answer.entries.val.find? (fun e => e.place = q) with
  | none => simp [hfind, fixed] at hv
  | some e =>
    rw [hfind] at hv
    have he := List.mem_of_find?_eq_some hfind
    obtain ⟨node, frame, hn, -⟩ := h.isAnswer.ruled e he
    cases ho : e.analysis.outcome with
    | Veto r => simp [reading, out, ho] at hv
    | Value w =>
      obtain rfl : val w = v := by simpa [reading, out, ho] using hv
      cases h.typed he node hn w ho with
      | list _ _ _ => trivial
      | item _ hi =>
        generalize node.ty.base = T at hi
        cases hi with
        | number _ hr => exact exact_fits hr
        | ratio _ hr => exact exact_fits hr
        | measure _ hr _ => exact exact_fits hr
        | _ => trivial

/-- A place of a term of instances that has an entry has instances as its values. -/
theorem place_instance (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {ds : alloc.vec.Vec Usize} (hl : node.ty.list = none)
    (hf : BaseFits node.ty.base (.Instance ds)) {v : Val}
    (hv : (analysisAt answer.entries.val e.place).outcome = .value v) : ∃ i, v = .instance i := by
  rw [Provenance.analysisAt_entry h.isAnswer.once he] at hv
  cases ho : e.analysis.outcome with
  | Veto r => simp [reading, out, ho] at hv
  | Value w =>
    have hty := h.typed he node hn w ho
    cases hty with
    | list hl' => exact absurd hl hl'
    | item _ hi =>
      generalize hb : node.ty.base = b at hf hi
      generalize hds : Base.Instance ds = b' at hf
      cases hi with
      | instance' _ _ _ => exact ⟨_, by simpa [reading, out, ho, val, item] using hv.symm⟩
      | row _ _ _ _ => exact ⟨_, by simpa [reading, out, ho, val, item] using hv.symm⟩
      | _ => cases hds; cases hf <;> simp_all [baseKind]

/-- A place of a term of measures that has an entry has measures as its values. -/
theorem place_measure (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {m : MeasureType} (hm : IsMeasure node.ty m) {v : Val}
    (hv : (analysisAt answer.entries.val e.place).outcome = .value v) :
    ∃ q F w, v = .measure q F w := by
  rw [Provenance.analysisAt_entry h.isAnswer.once he] at hv
  cases ho : e.analysis.outcome with
  | Veto r => simp [reading, out, ho] at hv
  | Value x =>
    have hty := h.typed he node hn x ho
    cases hty with
    | list hl' => exact absurd hm.1 hl'
    | item _ hi =>
      rw [hm.2] at hi
      cases hi with
      | measure _ _ _ =>
        exact ⟨_, _, _, by simpa [reading, out, ho, val, item, measureVal] using hv.symm⟩
      | _ => simp [baseKind] at *

/-- A place of a term of lists that has an entry has lists as its values. -/
theorem place_list (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    (hl : node.ty.list ≠ none) {v : Val}
    (hv : (analysisAt answer.entries.val e.place).outcome = .value v) :
    ∃ es, v = .list es ∧ es.length ≤ Usize.max := by
  rw [Provenance.analysisAt_entry h.isAnswer.once he] at hv
  cases ho : e.analysis.outcome with
  | Veto r => simp [reading, out, ho] at hv
  | Value w =>
    have hty := h.typed he node hn w ho
    cases hty with
    | @list es _ _ _ _ =>
      exact ⟨es.val.map element, by simpa [reading, out, ho, val] using hv.symm,
        by rw [List.length_map]; exact es.property⟩
    | item hl' _ => exact absurd hl' hl

theorem written_definition (hP : WrittenProgram p P) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) : ∃ D, P.definitions[d.val]? = some D ∧
      WrittenDefinition p definition D := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.definitions
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget d.val hl (by omega)⟩

theorem written_parameter {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {x : Nat} {parameter : Parameter}
    (hx : definition.parameters.val[x]? = some parameter) : ∃ q, D.parameters[x]? = some q ∧
      WrittenParameter p definition.parameters.val.length parameter q := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hD.parameters
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget x hl (by omega)⟩

theorem written_result {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {r : Nat} {o : Outlet}
    (hx : definition.outlets.val[r]? = some o) : ∃ q, D.results[r]? = some q ∧
      o.label.val = q.label ∧ WrittenTerm p definition.parameters.val.length o.body q.body := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hD.results
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget r hl (by omega)⟩

/-- What an application is written as. -/
theorem written_apply {count f n : Nat} {e : Usize} {args : List (Nat × Bool × Meaning.Term)}
    {providers : List (Nat × Meaning.Term)}
    (h : WrittenTerm p count e (.apply f n args providers)) : ∃ node a,
      p.terms.val[e.val]? = some node ∧ node.term = .Apply a ∧ a.definition.val = f ∧
      a.name.val = n ∧
      List.Forall₂ (fun b (x : Nat × Bool × Meaning.Term) =>
        b.literal = x.2.1 ∧ b.parameter.val = x.1 ∧
        (x.2.1 = false → WrittenTerm p count b.term x.2.2) ∧
        (x.2.1 = true → ∀ definition : Definition, p.definitions.val[f]? = some definition →
          WrittenTerm p definition.parameters.val.length b.term x.2.2)) a.arguments.val args ∧
      List.Forall₂ (fun b x => b.implicit.val = x.1 ∧ WrittenTerm p count b.term x.2)
        a.providers.val providers := by
  cases h with
  | apply hn ht hlen h1 h2 hl hlen' h3 h4 =>
    refine ⟨_, _, hn, ht, rfl, rfl, List.forall₂_iff_get.mpr ⟨hlen, fun i hi hi' => ?_⟩,
      List.forall₂_iff_get.mpr ⟨hlen', fun i hi hi' => ?_⟩⟩
    · have ha := List.getElem?_eq_getElem hi
      have hx := List.getElem?_eq_getElem hi'
      exact ⟨(h1 i _ _ ha hx).1, (h1 i _ _ ha hx).2, h2 i _ _ ha hx, hl i _ _ ha hx⟩
    · have ha := List.getElem?_eq_getElem hi
      have hx := List.getElem?_eq_getElem hi'
      exact ⟨h3 i _ _ ha hx, h4 i _ _ ha hx⟩

@[simp] theorem path_applied {Φ : Meaning.Frame} {f n : Nat}
    {args : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)} :
    (Meaning.Instance.applied Φ f n args providers).path = Φ.path ++ [.application n] := by
  cases Φ <;> simp [Meaning.Instance.path, Meaning.Frame.path]

theorem received_applied {Φ : Meaning.Frame} {f n g : Nat}
    {args : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)} :
    (Meaning.Instance.applied Φ f n args providers).received P g =
      match providers.find? (·.1 = g) with
      | some b => some (Φ, b.2)
      | none => Φ.binding P g := by
  cases Φ <;> simp only [Meaning.Instance.received, Meaning.Frame.binding] <;>
    cases providers.find? (·.1 = g) <;> rfl

@[simp] theorem path_row {i : Meaning.Instance} {l j d : Nat} :
    (Meaning.Instance.row i l j d).path = i.path ++ [.label l, .position j] := by
  simp [Meaning.Instance.path]

theorem received_row {i : Meaning.Instance} {l j d g : Nat} :
    (Meaning.Instance.row i l j d).received P g = (Meaning.Frame.mk i []).binding P g := by
  simp only [Meaning.Instance.received, Meaning.Frame.binding]

theorem countAt_of {frames : List Frame} {φ : Usize} {definition : Definition}
    (h : definitionAt p frames φ = some definition) :
    countAt p frames φ = definition.parameters.val.length := by
  unfold countAt
  rw [h]

/-- The definition of a frame. -/
theorem definitionAt_eq {frames : List Frame} {φ : Usize} {definition : Definition}
    (h : definitionAt p frames φ = some definition) : ∃ frame scope d, frames[φ.val]? = some frame ∧
      scopeAt p frame = some scope ∧ definitionOf scope = some d ∧
      p.definitions.val[d.val]? = some definition := by
  unfold definitionAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨frame, hf, scope, hs, d, hd, hdef⟩ := h
  exact ⟨frame, scope, d, hf, hs, hd, hdef⟩

theorem definitionAt_scope {frames : List Frame} {φ d : Usize} {frame : Frame} {scope : Scope}
    {definition : Definition} (hf : frames[φ.val]? = some frame)
    (hs : scopeAt p frame = some scope) (hd : definitionOf scope = some d)
    (hdd : p.definitions.val[d.val]? = some definition) :
    definitionAt p frames φ = some definition := by
  unfold scopeAt at hs
  simp [definitionAt, hf, hs, hd, hdd]

/-- The instance frame of a written instance. -/
structure InstanceIs (p : Program) (request : Request) (frames : List Frame) (φ : Usize)
    (i : Meaning.Instance) (frame : Frame) (d : Usize) (definition : Definition) : Prop where
  at' : frames[φ.val]? = some frame
  own : frame.instance = φ
  scope : scopeAt p frame = some (.Definition d)
  index : i.definition = d.val
  isOf : p.definitions.val[d.val]? = some definition
  variables' : frame.variables.val = []
  part : PartOf p request frame.part i.path d
  atFrame : definitionAt p frames φ = some definition

/-- A frame of a definition is in an instance of it. -/
theorem frame_in (h : AnswerOf p limits request answer) {φ d : Usize} {frame : Frame}
    {scope : Scope} (hf : answer.frames.val[φ.val]? = some frame)
    (hs : scopeAt p frame = some scope) (hd : definitionOf scope = some d) :
    ∃ inst definition, answer.frames.val[frame.instance.val]? = some inst ∧
      inst.instance = frame.instance ∧ p.definitions.val[d.val]? = some definition ∧
      inst.scope = definition.scope ∧ inst.part = frame.part ∧
      scopeAt p inst = some (.Definition d) ∧
      definitionAt p answer.frames.val φ = some definition := by
  obtain ⟨scope', hok⟩ := h.framesOk.each φ.val frame hf
  have hsc := hok.atScope
  rw [hs] at hsc
  obtain rfl := Option.some.inj hsc
  obtain ⟨inst, definition, hi, hii, hdd, hscope, hpart, -⟩ := hok.instance' d hd
  obtain ⟨⟨hkind, -⟩, -⟩ := premises_definition h.premises hdd
  refine ⟨inst, definition, hi, hii, hdd, hscope, hpart, ?_, definitionAt_scope hf hs hd hdd⟩
  unfold scopeAt
  rw [hscope]
  exact hkind

/-- The frame of an instance that is of a definition. -/
theorem own_frame (h : AnswerOf p limits request answer) {φ : Usize} {frame : Frame} {d : Usize}
    (hf : answer.frames.val[φ.val]? = some frame)
    (hs : scopeAt p frame = some (.Definition d)) : frame.instance = φ ∧
      frame.variables.val = [] ∧ ∃ definition, p.definitions.val[d.val]? = some definition ∧
      definitionAt p answer.frames.val φ = some definition := by
  obtain ⟨scope', hok⟩ := h.framesOk.each φ.val frame hf
  have hsc := hok.atScope
  rw [hs] at hsc
  obtain rfl := Option.some.inj hsc
  have hown : frame.instance = φ := UScalar.eq_of_val_eq (hok.own d rfl)
  obtain ⟨inst, definition, hi, -, hd, hscope, -, -, hda⟩ := frame_in h hf hs rfl
  rw [hown, hf] at hi
  obtain rfl := Option.some.inj hi
  obtain ⟨⟨hkind, -, hvars, -⟩, -⟩ := premises_definition h.premises hd
  refine ⟨hown, ?_, definition, hd, hda⟩
  have hcount := hok.bounds.count
  rw [hscope, hvars] at hcount
  exact List.length_eq_zero_iff.mp hcount

/-- The frames of an instance, by how they are made. -/
theorem instance_made (h : AnswerOf p limits request answer) {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i) : ∃ d origin outer part,
      IsInstance p answer.frames.val φ d origin outer part ∧ i.definition = d.val := by
  cases hi with
  | root => exact ⟨_, _, _, _, h.isAnswer.root.instance', rfl⟩
  | applied _ _ _ hmade _ _ => exact ⟨_, _, _, _, hmade, rfl⟩
  | row _ _ _ _ hmade _ => exact ⟨_, _, _, _, hmade, rfl⟩

/-- A written frame, in its instance. -/
theorem frame_of (h : AnswerOf p limits request answer) {φ : Usize} {Φ : Meaning.Frame}
    (hΦ : WrittenFrame p request answer.frames.val φ Φ) :
    (φ = 0#usize ∧ Φ = .root) ∨ ∃ frame scope d i inst definition,
      answer.frames.val[φ.val]? = some frame ∧ scopeAt p frame = some scope ∧
      definitionOf scope = some d ∧ WrittenInstance p request answer.frames.val frame.instance i ∧
      Φ.inst = some i ∧ Φ.path = i.path ∧
      answer.frames.val[frame.instance.val]? = some inst ∧ inst.part = frame.part ∧
      scopeAt p inst = some (.Definition d) ∧ p.definitions.val[d.val]? = some definition ∧
      definitionAt p answer.frames.val φ = some definition := by
  cases hΦ with
  | top => exact .inl ⟨rfl, rfl⟩
  | mk hf hs hd _ _ hi _ _ =>
    right
    obtain ⟨inst, definition, hin, -, hdd, -, hpart, hsi, hda⟩ := frame_in h hf hs hd
    exact ⟨_, _, _, _, inst, definition, hf, hs, hd, hi, rfl, rfl, hin, hpart, hsi, hdd, hda⟩
  | provider hf hs hd _ _ _ _ hi _ _ =>
    right
    obtain ⟨inst, definition, hin, -, hdd, -, hpart, hsi, hda⟩ := frame_in h hf hs hd
    exact ⟨_, _, _, _, inst, definition, hf, hs, hd, hi, rfl, rfl, hin, hpart, hsi, hdd, hda⟩

theorem root_at (h : AnswerOf p limits request answer) : ∃ frame,
    answer.frames.val[(0#usize : Usize).val]? = some frame ∧
    scopeAt p frame = some .Root ∧ frame.implicits.val = rootBindings p ∧
    frame.part = some 0#usize := by
  obtain ⟨f, hf, hs, hi, hp, -⟩ := h.isAnswer.root.root
  refine ⟨f, hf, ?_, hi, hp⟩
  unfold scopeAt
  rw [hs]
  exact (premises_root h.premises).1.1

/-- The request value of a parameter says which parameter it is. -/
theorem given_index (h : AnswerOf p limits request answer) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {x x' : Nat} {a b : Parameter}
    (ha : definition.parameters.val[x]? = some a) (hb : definition.parameters.val[x']? = some b)
    (hg : a.given = b.given) : x = x' := by
  obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
  obtain ⟨u, rfl⟩ := exists_index definition.parameters (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨u', rfl⟩ := exists_index definition.parameters (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨-, ⟨n1, hn1, -, ht1⟩, -⟩ := hparams u _ ha
  obtain ⟨-, ⟨n2, hn2, -, ht2⟩, -⟩ := hparams u' _ hb
  rw [hg, hn2] at hn1
  obtain rfl := Option.some.inj hn1
  rw [ht1] at ht2
  have : u = u' := by simpa using ht2
  rw [this]

/-- An instance is made in one way. -/
theorem one_origin {frames : List Frame} {φ d d' : Usize} {o o' : Origin}
    {outer outer' : List Binding} {part part' : Option Usize}
    (h : IsInstance p frames φ d o outer part) (h' : IsInstance p frames φ d' o' outer' part') :
    o = o' := by
  obtain ⟨_, _, _, g, -, -, -, hg, -, -, -, -, -, hgo, -⟩ := h.exists'
  obtain ⟨_, _, _, g', -, -, -, hg', -, -, -, -, -, hgo', -⟩ := h'.exists'
  rw [hg] at hg'
  obtain rfl := Option.some.inj hg'
  rw [← hgo, ← hgo']

/-- How a written instance is in the answer. -/
theorem instance_is (h : AnswerOf p limits request answer) {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i) :
    ∃ frame d definition, InstanceIs p request answer.frames.val φ i frame d definition := by
  induction hi using WrittenInstance.rec
    (motive_2 := fun φ Φ _ => ∀ i, Φ.inst = some i → ∃ frame inst d definition,
      answer.frames.val[φ.val]? = some frame ∧
      InstanceIs p request answer.frames.val frame.instance i inst d definition)
    (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) with
  | root =>
    obtain ⟨definition, k, f, g, h1, -, -, h4, -, h6, -, h8, -, -, -, h12, -, -, -, h16⟩ :=
      h.isAnswer.root.instance'.exists'
    obtain ⟨⟨hs, -⟩, -⟩ := premises_definition h.premises h1
    have hsc : scopeAt p g = some (.Definition p.root) := by
      unfold scopeAt
      rw [h6]
      exact hs
    exact ⟨g, p.root, definition, h4, h8, hsc, rfl, h1, h16, by rw [h12]; exact .root,
      definitionAt_of h4 hsc h1⟩
  | @applied φ place caller node a Φ args providers hn hterm hc hmade hΦ ht ih =>
    obtain ⟨callee, k, fr, g, hcd, -, -, hg, -, hgs, -, hgi, -, -, -, hgp, -, -, -, hgv⟩ :=
      hmade.exists'
    obtain ⟨⟨hkind, -⟩, -⟩ := premises_definition h.premises hcd
    have hsc : scopeAt p g = some (.Definition a.definition) := by
      unfold scopeAt
      rw [hgs]
      exact hkind
    refine ⟨g, a.definition, callee, hg, hgi, hsc, rfl, hcd, hgv, ?_, definitionAt_of hg hsc hcd⟩
    rw [path_applied, hgp]
    obtain ⟨scope', hsc', -, hsp⟩ := (premises_term h.premises hn).1
    rw [hterm] at hsp
    obtain ⟨⟨-, happ⟩, -⟩ := hsp
    -- the scope of the term is that of its frame
    have hcs : caller.scope = node.scope := by
      have hs := h.framesOk.tree.made φ.val g hg
      have hgo : g.origin = .Application place := by
        obtain ⟨callee', k', fr', g', -, -, -, hg', -, -, -, -, -, hgo', -⟩ := hmade.exists'
        rw [hg] at hg'
        obtain rfl := Option.some.inj hg'
        exact hgo'
      simp only [Made, hsc, IsMade, hgo] at hs
      obtain ⟨node', a', caller', hn', -, -, hc', -, hcs, -⟩ := hs
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact hcs
    rw [← hcs] at hsc'
    have hscope : scopeAt p caller = some scope' := hsc'
    rcases frame_of h hΦ with ⟨h0, rfl⟩ | ⟨frame, scope, d, i, inst, definition, hf, hs, hd, -, hin,
      hpath, hfi, hpart, hsi, hdd, -⟩
    · obtain ⟨root, hr, hrs, -, hrp⟩ := root_at h
      rw [h0, hr] at hc
      obtain rfl := Option.some.inj hc
      rw [hrs] at hscope
      obtain rfl := Option.some.inj hscope
      simp only [definitionOf] at happ
      rw [hrp]
      exact .rootChild happ.2 hn hterm
    · rw [hc] at hf
      obtain rfl := Option.some.inj hf
      rw [hs] at hscope
      obtain rfl := Option.some.inj hscope
      rw [hd] at happ
      obtain ⟨-, definition', hd', happ⟩ := happ
      obtain ⟨frame', inst', d', definition'', hf', hinst⟩ := ih i hin
      rw [hc] at hf'
      obtain rfl := Option.some.inj hf'
      have hsame := hinst.at'
      rw [hfi] at hsame
      obtain rfl := Option.some.inj hsame
      have hsame := hinst.scope
      rw [hsi] at hsame
      obtain rfl : d = d' := by simpa using hsame
      rw [hpath, ← hpart]
      exact .child hinst.part hd' happ hn hterm
  | @row φ place j d part i owner definition x parameter ho hda hx hpt hmade hΦ ih =>
    obtain ⟨callee, k, fr, g, hcd, -, -, hg, -, hgs, -, hgi, -, hgo, -, hgp, -, -, -, hgv⟩ :=
      hmade.exists'
    obtain ⟨⟨hkind, -⟩, -⟩ := premises_definition h.premises hcd
    have hsc : scopeAt p g = some (.Definition d) := by
      unfold scopeAt
      rw [hgs]
      exact hkind
    refine ⟨g, d, callee, hg, hgi, hsc, rfl, hcd, hgv, ?_, definitionAt_of hg hsc hcd⟩
    have hs := h.framesOk.tree.made φ.val g hg
    simp only [Made, hsc, IsMade, hgo] at hs
    obtain ⟨owner', d', definition', x', parameter', n, m, ho', -, hos, hd', hx', hpt', hrd, hon,
      hgm, hrow⟩ := hs
    rw [ho] at ho'
    obtain rfl := Option.some.inj ho'
    have hown := (own_frame h ho hos).1
    have hda' := definitionAt_of ho hos hd'
    rw [hda] at hda'
    obtain rfl := Option.some.inj hda'
    obtain ⟨frame', inst, dn, definition'', hf', hinst⟩ := ih i rfl
    rw [ho] at hf'
    obtain rfl := Option.some.inj hf'
    have hsame := hinst.at'
    rw [hown, ho] at hsame
    obtain rfl := Option.some.inj hsame
    have hsame := hinst.scope
    rw [hos] at hsame
    obtain rfl : d' = dn := by simpa using hsame
    obtain rfl := given_index h hd' hx hx' (hpt.symm.trans hpt')
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    have hpo := hinst.part
    rw [hon] at hpo
    rw [path_row, hgm]
    exact .row hpo hd' hx hrd hrow
  | top => rename_i i hin; simp [Meaning.Frame.inst] at hin
  | mk hf _ _ _ _ _ _ _ ih _ =>
    rename_i i hin
    obtain rfl : _ = i := by simpa [Meaning.Frame.inst] using hin
    obtain ⟨inst, d, definition, hinst⟩ := ih
    exact ⟨_, inst, d, definition, hf, hinst⟩
  | provider hf _ _ _ _ _ _ _ _ _ ih _ =>
    rename_i i hin
    obtain rfl : _ = i := by simpa [Meaning.Frame.inst] using hin
    obtain ⟨inst, d, definition, hinst⟩ := ih
    exact ⟨_, inst, d, definition, hf, hinst⟩
  | ready => trivial
  | place => trivial
  | boolean => trivial
  | number => trivial
  | ratio => trivial
  | measure => trivial
  | owned => trivial
  | instance' => trivial
  | text => trivial
  | date => trivial
  | time => trivial
  | range => trivial
  | index => trivial
  | list => trivial

/-- The path of an instance is that of its frame. -/
theorem instance_path (h : AnswerOf p limits request answer) {φ : Usize} {i j : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i)
    (hj : WrittenInstance p request answer.frames.val φ j) : i.path = j.path := by
  have hrootI := h.isAnswer.root.instance'
  obtain ⟨root, hr, hrs, -⟩ := root_at h
  induction hi using WrittenInstance.rec
    (motive_2 := fun φ Φ _ => ∀ Φ', WrittenFrame p request answer.frames.val φ Φ' →
      Φ.path = Φ'.path)
    (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) generalizing j with
  | root =>
    generalize hφ : (2#usize : Usize) = φ at hj
    cases hj with
    | root => rfl
    | applied _ _ _ hmade => cases one_origin hrootI (hφ ▸ hmade)
    | row _ _ _ _ hmade => cases one_origin hrootI (hφ ▸ hmade)
  | @applied φ place caller node a Φ args providers hn hterm hc hmade hΦ ht ih =>
    cases hj with
    | root => cases one_origin hrootI hmade
    | applied hn' hterm' _ hmade' hΦ' _ =>
      cases one_origin hmade hmade'
      rw [path_applied, path_applied, ih _ hΦ']
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hterm'
      obtain rfl : a = _ := by simpa using hterm'
      rfl
    | row _ _ _ _ hmade' => cases one_origin hmade hmade'
  | @row φ place j d part i owner definition x parameter ho hda hx hpt hmade hΦ ih =>
    cases hj with
    | root => cases one_origin hrootI hmade
    | applied _ _ _ hmade' => cases one_origin hmade hmade'
    | row ho' hda' hx' hpt' hmade' hΦ' =>
      cases one_origin hmade hmade'
      rw [hda] at hda'
      obtain rfl := Option.some.inj hda'
      obtain ⟨_, _, d', -, -, -, hd'⟩ := definitionAt_eq hda
      obtain rfl := given_index h hd' hx hx' (hpt.symm.trans hpt')
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      have := ih _ hΦ'
      simp only [Meaning.Frame.path] at this
      rw [path_row, path_row, this]
  | top =>
    rename_i Φ' hΦ'
    generalize hφ : (0#usize : Usize) = φ at hΦ'
    cases hΦ' with
    | top => rfl
    | mk hf hs hd =>
      rw [← hφ, hr] at hf
      obtain rfl := Option.some.inj hf
      rw [hrs] at hs
      obtain rfl := Option.some.inj hs
      simp [definitionOf] at hd
    | provider hf hs hd =>
      rw [← hφ, hr] at hf
      obtain rfl := Option.some.inj hf
      rw [hrs] at hs
      obtain rfl := Option.some.inj hs
      simp [definitionOf] at hd
  | mk hf hs hd _ _ _ _ _ ih _ =>
    rename_i Φ' hΦ'
    cases hΦ' with
    | top =>
      rw [hr] at hf
      obtain rfl := Option.some.inj hf
      rw [hrs] at hs
      obtain rfl := Option.some.inj hs
      simp [definitionOf] at hd
    | mk hf' _ _ _ _ hi' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact ih hi'
    | provider hf' _ _ _ _ _ _ hi' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact ih hi'
  | provider hf hs hd _ _ _ _ _ _ _ ih _ =>
    rename_i Φ' hΦ'
    cases hΦ' with
    | top =>
      rw [hr] at hf
      obtain rfl := Option.some.inj hf
      rw [hrs] at hs
      obtain rfl := Option.some.inj hs
      simp [definitionOf] at hd
    | mk hf' _ _ _ _ hi' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact ih hi'
    | provider hf' _ _ _ _ _ _ hi' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact ih hi'
  | ready => trivial
  | place => trivial
  | boolean => trivial
  | number => trivial
  | ratio => trivial
  | measure => trivial
  | owned => trivial
  | instance' => trivial
  | text => trivial
  | date => trivial
  | time => trivial
  | range => trivial
  | index => trivial
  | list => trivial

/-- The place of a parameter has one key. -/
theorem key_of (h : AnswerOf p limits request answer) {φ : Usize} {i : Meaning.Instance}
    {frame : Frame} {d : Usize} {definition : Definition}
    (hi : WrittenInstance p request answer.frames.val φ i)
    (hii : InstanceIs p request answer.frames.val φ i frame d definition) {x : Usize}
    {parameter : Parameter} (hx : definition.parameters.val[x.val]? = some parameter)
    (key : Meaning.Key) : Specification.KeyOf p request answer.frames.val ⟨φ, parameter.term⟩ key ↔
      key = i.path ++ [.label parameter.label.val] := by
  constructor
  · rintro ⟨j, definition', parameter', hj, hd, hm, hterm, rfl⟩
    obtain ⟨frame', d', definition'', hji⟩ := instance_is h hj
    have hfr := hji.at'
    rw [hii.at'] at hfr
    obtain rfl := Option.some.inj hfr
    have hsc := hji.scope
    rw [hii.scope] at hsc
    obtain rfl : d = d' := by simpa using hsc
    rw [hji.index, hii.isOf] at hd
    obtain rfl := Option.some.inj hd
    obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hii.isOf
    obtain ⟨⟨n1, hn1, -, ht1⟩, -⟩ := hparams x _ hx
    obtain ⟨u, hu⟩ := exists_index definition.parameters hy
    obtain ⟨⟨n2, hn2, -, ht2⟩, -⟩ := hparams u _ (by rw [hu]; exact List.getElem?_eq_getElem hy)
    simp only at hterm
    rw [← hterm, hn1] at hn2
    obtain rfl := Option.some.inj hn2
    rw [ht1] at ht2
    obtain rfl : x = u := by simpa using ht2
    subst hu
    rw [List.getElem?_eq_getElem hy] at hx
    obtain rfl := Option.some.inj hx
    rw [instance_path h hj hi]
  · rintro rfl
    exact ⟨i, definition, parameter, hi, by rw [hii.index]; exact hii.isOf,
      List.mem_of_getElem? hx, rfl, rfl⟩

/-- The instance frame of a written instance. -/
theorem instance_frame {frames : List Frame} {φ : Usize} {i : Meaning.Instance}
    {frame : Frame} {d : Usize} {definition : Definition}
    (hi : WrittenInstance p request frames φ i)
    (hii : InstanceIs p request frames φ i frame d definition) :
    WrittenFrame p request frames φ i.frame :=
  .mk hii.at' hii.scope rfl (by rw [hii.own]; exact hii.at') rfl
    (by rw [hii.own]; exact hi) (by rw [hii.variables']; rfl)
    (by rw [hii.variables']; intro k b v hb; simp at hb)

/-- The provider of an implicit parameter, among providers that are written. -/
theorem written_provider {count : Nat} {g : Nat} : ∀ {xs : List Provider}
    {ys : List (Nat × Meaning.Term)},
    List.Forall₂ (fun b x => b.implicit.val = x.1 ∧ WrittenTerm p count b.term x.2) xs ys →
    (providerOf xs g = none ∧ ys.find? (·.1 = g) = none) ∨
    ∃ e y, providerOf xs g = some e ∧ ys.find? (·.1 = g) = some y ∧ WrittenTerm p count e y.2
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | b :: xs, y :: ys, .cons ⟨hb, hw⟩ hrest => by
    by_cases hg : b.implicit.val = g
    · refine .inr ⟨b.term, y, ?_, ?_, hw⟩
      · simp [providerOf, hg]
      · simp [← hb, hg]
    · have hy : ¬ y.1 = g := by rw [← hb]; exact hg
      have := written_provider (g := g) hrest
      simpa [providerOf, List.find?_cons, hg, hy] using this

/-- A binding is of a term with its frame, or the root binding. -/
def BindingIs (p : Program) (request : Request) (frames : List Frame) :
    Binding → Option (Meaning.Frame × Meaning.Term) → Prop
  | .Root, none => True
  | .Place pl, some (Φ, t) => WrittenFrame p request frames pl.frame Φ ∧
      WrittenTerm p (countAt p frames pl.frame) pl.term t
  | _, _ => False

/-- 5.4: providers bind inside other bindings. -/
theorem bind_is {frames : List Frame} {providers : List Provider} {ys : List (Nat × Meaning.Term)}
    {φ : Usize} {Φ : Meaning.Frame} {outer : List Binding}
    {received : Nat → Option (Meaning.Frame × Meaning.Term)}
    (hΦ : WrittenFrame p request frames φ Φ)
    (hp : List.Forall₂ (fun b x => b.implicit.val = x.1 ∧
      WrittenTerm p (countAt p frames φ) b.term x.2) providers ys)
    (ho : ∀ g b, outer[g]? = some b → BindingIs p request frames b (received g)) {g : Nat}
    {b : Binding} (hb : (Specification.bind providers φ outer)[g]? = some b) :
    BindingIs p request frames b (match ys.find? (·.1 = g) with
      | some y => some (Φ, y.2)
      | none => received g) := by
  unfold Specification.bind at hb
  rw [List.getElem?_mapIdx] at hb
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases written_provider (g := g) hp with ⟨h1, h2⟩ | ⟨e, y, h1, h2, hw⟩
  · rw [h1, h2]
    exact ho g b' hb'
  · rw [h1, h2]
    exact ⟨hΦ, hw⟩

/-- The bindings of a written frame. -/
theorem binding_is (h : AnswerOf p limits request answer) (hP : WrittenProgram p P) {φ : Usize}
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val φ Φ) {frame : Frame}
    (hf : answer.frames.val[φ.val]? = some frame) {g : Nat} {b : Binding}
    (hb : frame.implicits.val[g]? = some b) :
    BindingIs p request answer.frames.val b (Φ.binding P g) := by
  induction hΦ using WrittenFrame.rec
    (motive_1 := fun φ i _ => ∀ (k : Usize) (frame : Frame), φ.val = k.val + 1 →
      answer.frames.val[k.val]? = some frame → ∀ g b, frame.implicits.val[g]? = some b →
      BindingIs p request answer.frames.val b (i.received P g))
    (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) generalizing frame b g with
  | root =>
    rename_i k frame hk hf g b hb
    obtain ⟨definition, k', f, g', h1, h2, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ :=
      h.isAnswer.root.instance'.exists'
    obtain rfl : k = k' := UScalar.eq_of_val_eq (by omega)
    rw [h3] at hf
    obtain rfl := Option.some.inj hf
    rw [h13] at hb
    unfold rootBindings at hb
    rw [List.getElem?_map] at hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    trivial
  | @applied φ place caller node a Φ args providers hn hterm hc hmade hΦ ht ih =>
    rename_i k frame hk hf g b hb
    obtain ⟨definition, k', f, g', h1, h2, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := hmade.exists'
    obtain rfl : k = k' := UScalar.eq_of_val_eq (by omega)
    rw [h3] at hf
    obtain rfl := Option.some.inj hf
    rw [h13] at hb
    obtain ⟨node', a', hn', hterm', -, -, -, hprov⟩ := written_apply ht
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [hterm] at hterm'
    obtain rfl : a = a' := by simpa using hterm'
    rw [received_applied]
    exact bind_is hΦ hprov (fun g b hb => ih hc hb) hb
  | @row φ place j d part i owner definition x parameter ho hda hx hpt hmade hΦ ih =>
    rename_i k frame hk hf g b hb
    obtain ⟨_, k', f, g', h1, h2, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := hmade.exists'
    obtain rfl : k = k' := UScalar.eq_of_val_eq (by omega)
    rw [h3] at hf
    obtain rfl := Option.some.inj hf
    rw [h13] at hb
    rw [received_row]
    exact ih ho hb
  | top =>
    obtain ⟨root, hr, -, hri, -⟩ := root_at h
    rw [hr] at hf
    obtain rfl := Option.some.inj hf
    rw [hri] at hb
    unfold rootBindings at hb
    rw [List.getElem?_map] at hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    trivial
  | @mk φ frame' scope dn inst i ρ hf' hs hdn hin himp hi _ _ ih _ =>
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    rw [himp] at hb
    obtain ⟨d, origin, outer, part, hmade, hid⟩ := instance_made h hi
    obtain ⟨definition, k, f, g', h1, h2, h3, h4, h5, -, h7, -, -, -, -, -, h13, h14, h15, -⟩ :=
      hmade.exists'
    rw [hin] at h4
    obtain rfl := Option.some.inj h4
    rw [h14] at hb
    obtain ⟨⟨-, hkind, -⟩, -⟩ := premises_definition h.premises h1
    have hsk : scopeAt p f = some (.Provider d) := by
      unfold scopeAt
      rw [h5]
      exact hkind
    have hprov : WrittenFrame p request answer.frames.val k (.provider i []) :=
      .provider h3 hsk rfl (by rw [h7]; exact h2) h3 hsk rfl (by rw [h7]; exact hi)
        (by rw [h15]; rfl) (by rw [h15]; intro k b v hb; simp at hb)
    obtain ⟨D, hD, hDw⟩ := written_definition hP h1
    have hpd : ∀ g, P.provider i g = (D.providers.find? (·.1 = g)).map (·.2) := by
      intro g
      unfold Meaning.Program.provider Meaning.Program.definitionOf
      rw [hid, hD]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases D.providers.find? (·.1 = g) <;> rfl
    have hbi := bind_is (ys := D.providers) (received := fun g => i.received P g) hprov
      (by
        rw [countAt_of (definitionAt_scope h3 hsk rfl h1)]
        exact hDw.providers)
      (fun g b hb => ih k f h2 h3 g b (by rw [h13]; exact hb)) hb
    simp only [Meaning.Frame.binding, hpd]
    cases hfind : D.providers.find? (·.1 = g) with
    | some y => rw [hfind] at hbi; exact hbi
    | none => rw [hfind] at hbi; exact hbi
  | @provider φ frame' scope dn d' i ρ k own hf' hs hdn hk hown hos himp hi _ _ ih _ =>
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    rw [himp] at hb
    exact ih k own hk hown g b hb
  | ready => trivial
  | place => trivial
  | boolean => trivial
  | number => trivial
  | ratio => trivial
  | measure => trivial
  | owned => trivial
  | instance' => trivial
  | text => trivial
  | date => trivial
  | time => trivial
  | range => trivial
  | index => trivial
  | list => trivial

/-- The field of a definition with a label. -/
theorem written_field {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {label : Usize} {f : Usize × Ty × Usize}
    (hf : fieldOf definition label = some f) :
    (∃ (x : Nat) (parameter : Parameter), definition.parameters.val[x]? = some parameter ∧
      f.2.2 = parameter.term ∧ D.field label.val = some (.parameter x)) ∨
    (∃ (r : Nat) (o : Outlet), definition.outlets.val[r]? = some o ∧ f.2.2 = o.body ∧
      D.field label.val = some (.result r)) := by
  have hlabels : ∀ {A B : Type} {R : A → B → Prop} {la : A → Usize} {lb : B → Nat} {xs : List A}
      {ys : List B}, List.Forall₂ R xs ys → (∀ a b, R a b → (la a).val = lb b) →
      xs.findIdx? (fun a => la a = label) = ys.findIdx? (fun b => lb b = label.val) := by
    intro A B R la lb xs ys hall hl
    induction hall with
    | nil => rfl
    | cons hab _ ih =>
      have := hl _ _ hab
      simp only [List.findIdx?_cons, ih]
      simp only [← this, UScalar.eq_equiv]
  have hps := hlabels (la := fun x => x.label) (lb := fun q => q.label) hD.parameters
    fun a b hab => hab.label
  have hrs := hlabels (la := fun o => o.label) (lb := fun q => q.label) hD.results
    fun a b hab => hab.1
  unfold fieldOf fields at hf
  rw [List.find?_append] at hf
  unfold Meaning.Definition.field
  rw [← hps, ← hrs]
  cases hx : definition.parameters.val.findIdx? (fun x => x.label = label) with
  | some x =>
    obtain ⟨hlt, hlab, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hx
    left
    refine ⟨x, definition.parameters.val[x], List.getElem?_eq_getElem hlt, ?_, rfl⟩
    have : (definition.parameters.val.map fun x => (x.label, x.declared, x.term)).find?
        (fun f => f.1 = label) = some ((definition.parameters.val[x]).label,
          (definition.parameters.val[x]).declared, (definition.parameters.val[x]).term) := by
      rw [List.find?_map, List.find?_eq_some_iff_getElem.mpr ⟨by simpa using hlab, x, hlt, rfl,
        fun j hj => by simpa using hbefore j hj⟩]
      rfl
    rw [this] at hf
    simp only [Option.some_or, Option.some.injEq] at hf
    rw [← hf]
  | none =>
    right
    have : (definition.parameters.val.map fun x => (x.label, x.declared, x.term)).find?
        (fun f => f.1 = label) = none := by
      rw [List.find?_map, Option.map_eq_none_iff, List.find?_eq_none]
      intro a ha
      have := List.findIdx?_eq_none_iff.mp hx a ha
      simpa using this
    rw [this, Option.none_or, List.find?_map] at hf
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨hlab, r, hr, hor, hbefore⟩ := List.find?_eq_some_iff_getElem.mp ho
    have hidx : definition.outlets.val.findIdx? (fun o => o.label = label) = some r :=
      List.findIdx?_eq_some_iff_getElem.mpr ⟨hr, by rw [hor]; simpa using hlab,
        fun j hj => by simpa using hbefore j hj⟩
    exact ⟨r, o, by rw [← hor]; exact List.getElem?_eq_getElem hr, rfl, by rw [hidx]; rfl⟩

/-- The argument that binds a parameter of a written instance. -/
theorem written_argument (h : AnswerOf p limits request answer) {φ : Usize} {i : Meaning.Instance}
    {frame : Frame} (hi : WrittenInstance p request answer.frames.val φ i)
    (hf : answer.frames.val[φ.val]? = some frame) (x : Usize) :
    (argumentPlace p frame φ x = none ∧ i.argument x.val = none) ∨
    ∃ place Φ t, argumentPlace p frame φ x = some place ∧
      i.argument x.val = some (Φ, t) ∧
      WrittenFrame p request answer.frames.val place.frame Φ ∧
      WrittenTerm p (countAt p answer.frames.val place.frame) place.term t := by
  obtain ⟨own, dn, callee, hii⟩ := instance_is h hi
  have hown := instance_frame hi hii
  cases hi with
  | root =>
    obtain ⟨definition, k, f, g, -, -, -, h4, -, -, -, -, -, h10, -⟩ :=
      h.isAnswer.root.instance'.exists'
    rw [h4] at hf
    obtain rfl := Option.some.inj hf
    left
    exact ⟨by unfold argumentPlace; rw [h10], rfl⟩
  | row _ _ _ _ hmade _ =>
    obtain ⟨_, _, _, g, -, -, -, hg, -, -, -, -, -, horigin, -⟩ := hmade.exists'
    rw [hf] at hg
    obtain rfl := Option.some.inj hg
    left
    exact ⟨by unfold argumentPlace; rw [horigin], rfl⟩
  | @applied _ place caller node a Φ args providers hn hterm hc hmade hΦ ht =>
    obtain ⟨_, _, _, g, -, -, -, hg, -, -, -, -, -, horigin, -⟩ := hmade.exists'
    rw [hf] at hg
    obtain rfl := Option.some.inj hg
    obtain ⟨node', a', hn', hterm', -, -, hargs, -⟩ := written_apply ht
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [hterm] at hterm'
    obtain rfl : a = a' := by simpa using hterm'
    have hplace : argumentPlace p frame φ x = (argumentOf a.arguments.val x).map
        (fun b => ⟨if b.literal then φ else place.frame, b.term⟩) := by
      unfold argumentPlace
      rw [horigin]
      simp only [hn, hterm]
    have hfind : ∀ {xs : List Argument} {ys : List (Nat × Bool × Meaning.Term)},
        List.Forall₂ (fun b (x : Nat × Bool × Meaning.Term) =>
          b.literal = x.2.1 ∧ b.parameter.val = x.1 ∧
          (x.2.1 = false →
            WrittenTerm p (countAt p answer.frames.val place.frame) b.term x.2.2) ∧
          (x.2.1 = true → ∀ definition : Definition,
            p.definitions.val[a.definition.val]? = some definition →
            WrittenTerm p definition.parameters.val.length b.term x.2.2)) xs ys →
        (argumentOf xs x = none ∧ ys.find? (fun b => b.1 = x.val) = none) ∨
        ∃ b y, argumentOf xs x = some b ∧ ys.find? (fun b => b.1 = x.val) = some y ∧
          b.literal = y.2.1 ∧ WrittenTerm p (countAt p answer.frames.val
            (if b.literal then φ else place.frame)) b.term y.2.2 := by
      intro xs ys hall
      induction hall with
      | nil => exact .inl ⟨rfl, rfl⟩
      | @cons b y xs ys hby _ ih =>
        obtain ⟨hl, hp, hw, hwl⟩ := hby
        unfold argumentOf at ih ⊢
        by_cases hx : b.parameter = x
        · refine .inr ⟨b, y, ?_, ?_, hl, ?_⟩
          · simp [hx]
          · simp [← hp, hx]
          · rw [hl]
            cases hy : y.2.1 with
            | false => exact hw hy
            | true =>
              simp only [ite_true]
              rw [countAt_of hii.atFrame]
              refine hwl hy callee ?_
              have := hii.isOf
              rwa [← hii.index] at this
        · have hy : ¬ y.1 = x.val := by
            rw [← hp]
            exact fun he => hx (UScalar.eq_of_val_eq he)
          simp only [List.find?_cons, hx, hy, decide_false]
          exact ih
    rcases hfind hargs with ⟨h1, h2⟩ | ⟨b, y, h1, h2, hl, hw⟩
    · left
      refine ⟨by rw [hplace, h1]; rfl, ?_⟩
      simp only [Meaning.Instance.argument, h2, Option.map_none]
    · right
      refine ⟨⟨if b.literal then φ else place.frame, b.term⟩,
        if y.2.1 then Meaning.Instance.frame (.applied Φ a.definition.val a.name.val args providers)
          else Φ, y.2.2, ?_, ?_, ?_, hw⟩
      · rw [hplace, h1]
        rfl
      · simp only [Meaning.Instance.argument, h2, Option.map_some]
      · rw [hl]
        cases y.2.1 with
        | false => exact hΦ
        | true => exact hown

/-- The unit of a family. -/
theorem unit_means (hP : WrittenProgram p P) (F u : Usize) :
    (unitOf p F u = none ∧ P.unit F.val u.val = none) ∨
    ∃ unit s, unitOf p F u = some unit ∧ P.unit F.val u.val = some s ∧
      WrittenScale p unit.scale s := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.families
  unfold unitOf Meaning.Program.unit
  rcases Nat.lt_or_ge F.val p.families.val.length with hF | hF
  · have hf := List.getElem?_eq_getElem hF
    have hf' := List.getElem?_eq_getElem (l := P.families) (i := F.val) (by omega)
    obtain ⟨hul, huget⟩ := List.forall₂_iff_get.mp (hget F.val hF (by omega))
    simp only [List.get_eq_getElem] at hul huget
    rw [hf, hf']
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases Nat.lt_or_ge u.val (p.families.val[F.val]).units.val.length with hu | hu
    · right
      exact ⟨_, _, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem (by omega),
        huget u.val hu (by omega)⟩
    · left
      exact ⟨List.getElem?_eq_none hu, List.getElem?_eq_none (by omega)⟩
  · left
    rw [List.getElem?_eq_none hF, List.getElem?_eq_none (by omega)]
    exact ⟨rfl, rfl⟩

/-- The units with scales that definitions give. -/
theorem dynamics_means (hP : WrittenProgram p P) (F : Usize) (us : List Usize) :
    (dynamicUnits p F us).map (·.val) = P.dynamics F.val (us.map (·.val)) := by
  have hgen : ∀ (us all : List Usize),
      (us.foldl (fun all u =>
        match unitOf p F u with
        | some unit => match unit.scale with
          | Scale.Dynamic _ => if u ∈ all then all else all ++ [u]
          | Scale.Literal _ => all
        | none => all) all).map (·.val) =
      (us.map (·.val)).foldl (fun all u =>
        match P.unit F.val u with
        | some (.dynamic _) => if u ∈ all then all else all ++ [u]
        | _ => all) (all.map (·.val)) := by
    intro us
    induction us with
    | nil => intro all; rfl
    | cons u us ih =>
      intro all
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
      congr 1
      rcases unit_means hP F u with ⟨h1, h2⟩ | ⟨unit, s, h1, h2, h3⟩
      · rw [h1, h2]
      · rw [h1, h2]
        cases hsc : unit.scale with
        | Literal q =>
          rw [hsc] at h3
          cases h3
          simp [hsc]
        | Dynamic ds =>
          rw [hsc] at h3
          cases h3 with
          | dynamic _ =>
          have hiff : u ∈ all ↔ u.val ∈ all.map (·.val) := by
            rw [List.mem_map]
            exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨x, hx, hxu⟩ => UScalar.eq_of_val_eq hxu ▸ hx⟩
          simp only [hsc]
          by_cases hm : u ∈ all
          · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
          · rw [ite_eq_right hm, ite_eq_right fun h => hm (hiff.mpr h)]
            simp
  exact hgen us []

/-- The places of the scales of units, for an owner. -/
theorem scale_terms (hP : WrittenProgram p P) {w : Usize}
    {i : Meaning.Instance} {frame : Frame} {d : Usize} {definition : Definition}
    {frames : List Frame} (hwi : WrittenInstance p request frames w i)
    (hii : InstanceIs p request frames w i frame d definition) (F : Usize) :
    ∀ us : List Usize, List.Forall₂ (fun pl x => WrittenFrame p request frames pl.frame x.1 ∧
      WrittenTerm p (countAt p frames pl.frame) pl.term x.2) (scalePlaces p d F us w)
      (P.scaleTerms F.val (us.map (·.val)) i)
  | [] => .nil
  | u :: us => by
    have ih := scale_terms hP hwi hii F us
    unfold scalePlaces Meaning.Program.scaleTerms at ih ⊢
    rw [List.map_cons]
    rcases unit_means hP F u with ⟨h1, h2⟩ | ⟨unit, s, h1, h2, h3⟩
    · rw [List.filterMap_cons_none (by rw [h1]; rfl), List.filterMap_cons_none (by rw [h2])]
      exact ih
    · cases hsc : unit.scale with
      | Literal q =>
        rw [hsc] at h3
        cases h3
        rw [List.filterMap_cons_none (by rw [h1]; simp [hsc]),
          List.filterMap_cons_none (by rw [h2])]
        exact ih
      | Dynamic ds =>
        rw [hsc] at h3
        cases h3 with
        | @dynamic _ xs hds =>
          have hfind : ∀ {ds : List Declarer} {xs : List (Nat × Meaning.Term)},
              List.Forall₂ (fun d x => d.definition.val = x.1 ∧ ∃ definition,
                p.definitions.val[d.definition.val]? = some definition ∧
                WrittenTerm p definition.parameters.val.length d.term x.2) ds xs →
              (declarerOf ds d = none ∧ xs.find? (·.1 = i.definition) = none) ∨
              ∃ e x, declarerOf ds d = some e ∧ xs.find? (·.1 = i.definition) = some x ∧
                WrittenTerm p definition.parameters.val.length e x.2 := by
            intro ds xs hall
            induction hall with
            | nil => exact .inl ⟨rfl, rfl⟩
            | @cons dc x ds xs hdx _ ih =>
              obtain ⟨hdv, definition', hd', hw⟩ := hdx
              by_cases hdd : dc.definition = d
              · subst hdd
                rw [hii.isOf] at hd'
                obtain rfl := Option.some.inj hd'
                refine .inr ⟨dc.term, x, by simp [declarerOf], ?_, hw⟩
                simp [hii.index, hdv]
              · have hne : ¬ x.1 = i.definition := by
                  rw [hii.index, ← hdv]
                  exact fun h => hdd (UScalar.eq_of_val_eq h)
                simpa [declarerOf, List.find?_cons, hdd, hne] using ih
          rcases hfind hds with ⟨hn1, hn2⟩ | ⟨e, x, hs1, hs2, hw⟩
          · rw [List.filterMap_cons_none (by rw [h1]; simp [hsc, hn1]),
              List.filterMap_cons_none (by rw [h2]; simp [hn2])]
            exact ih
          · rw [List.filterMap_cons_some (b := ⟨w, e⟩) (by rw [h1]; simp [hsc, hs1]),
              List.filterMap_cons_some (b := (i.frame, x.2)) (by rw [h2]; simp [hs2])]
            refine .cons ⟨instance_frame hwi hii, ?_⟩ ih
            rw [countAt_of hii.atFrame]
            exact hw

/-- The scale of a unit. -/
theorem scale_means (hP : WrittenProgram p P) {frames : List Frame} (F : Usize) (us : List Usize)
    {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) (u : Usize) :
    scaleOf p F us vs u = P.scale F.val (us.map (·.val)) ws u.val := by
  unfold scaleOf Meaning.Program.scale
  rcases unit_means hP F u with ⟨h1, h2⟩ | ⟨unit, s, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases hsc : unit.scale with
    | Literal q =>
      rw [hsc] at h3
      cases h3
      simp [hsc]
    | Dynamic ds =>
      rw [hsc] at h3
      cases h3 with
      | dynamic _ =>
      simp only [hsc]
      have hgen : ∀ {us : List Usize} {vs : List Val} {ws : List Meaning.Value},
          List.Forall₂ (WrittenValue p request frames) vs ws →
          (match (us.zip vs).find? (fun x => x.1 = u) with
            | some (_, .number q) => q
            | _ => (0 : ℚ)) =
          match ((us.map (·.val)).zip ws).find? (·.1 = u.val) with
            | some (_, .number q) => q
            | _ => 0 := by
        intro us
        induction us with
        | nil => intro vs ws _; rfl
        | cons x us ih =>
          intro vs ws hall
          cases hall with
          | nil => simp
          | @cons v w vs ws hv hrest =>
            rw [List.zip_cons_cons, List.map_cons, List.zip_cons_cons]
            by_cases hx : x = u
            · subst hx
              simp only [List.find?_cons, decide_true]
              cases hv <;> rfl
            · have hxv : ¬ x.val = u.val := fun h => hx (UScalar.eq_of_val_eq h)
              simp only [List.find?_cons, hx, hxv, decide_false]
              exact ih hrest
      exact hgen h

/-- 7.8: the request value of a parameter. -/
theorem given_means (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {φ d : Usize} {definition : Definition} {x : Usize}
    {parameter : Parameter} (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hpl : e.place = ⟨φ, parameter.given⟩) :
    ∃ reads, readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      GivenRule p request answer.frames.val (analysisAt answer.entries.val) ⟨φ, parameter.given⟩ x
        (analysisAt answer.entries.val ⟨φ, parameter.given⟩) reads := by
  obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
  obtain ⟨-, ⟨node, hn, -, hterm⟩, -⟩ := hparams x parameter hx
  obtain ⟨node', frame, hn', -, -, reads, hreads, hrule⟩ := h.isAnswer.ruled e he
  rw [hpl, hn] at hn'
  obtain rfl := Option.some.inj hn'
  rw [hterm] at hrule
  refine ⟨reads, hreads, ?_⟩
  rw [← hpl, Provenance.analysisAt_entry h.isAnswer.once he]
  exact hrule

/-- What a read of a parameter gives does not depend on the variables. -/
theorem parameter_anywhere {Φ Φ' : Meaning.Frame} {x : Nat} {o : Meaning.Outcome}
    (hi : Φ.inst = Φ'.inst) (h : Meaning.Evaluates P σ Φ (.parameter x) o) :
    Meaning.Evaluates P σ Φ' (.parameter x) o := by
  cases h with
  | parameter h1 h2 h3 h4 h5 => exact .parameter (hi ▸ h1) h2 h3 h4 h5

/-- Every entry in a written frame, of a term that is written, has the outcome of that term. -/
theorem entry_means (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) :
    ∀ (i : Nat) (e : Entry), answer.entries.val[i]? = some e →
      ∀ Φ, WrittenFrame p request answer.frames.val e.place.frame Φ →
      ∀ t, WrittenTerm p (countAt p answer.frames.val e.place.frame) e.place.term t →
        Means p request answer.frames.val P σ Φ (analysisAt answer.entries.val) e.place t := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he Φ hΦ t ht
    have hmem := List.mem_of_getElem? he
    obtain ⟨node, frame, hn, hframe, hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e hmem
    rw [← Provenance.analysisAt_entry h.isAnswer.once hmem] at hrule
    -- in the frame of a definition: its instance, and the definition
    have hin : ∀ {scope dn}, scopeAt p frame = some scope → definitionOf scope = some dn →
        ∃ i inst d D, Φ.inst = some i ∧
          WrittenInstance p request answer.frames.val frame.instance i ∧
          InstanceIs p request answer.frames.val frame.instance i inst dn d ∧
          countAt p answer.frames.val e.place.frame = d.parameters.val.length ∧
          countAt p answer.frames.val frame.instance = d.parameters.val.length ∧
          definitionAt p answer.frames.val e.place.frame = some d ∧
          P.definitionOf i = some D ∧ WrittenDefinition p d D ∧
          WrittenFrame p request answer.frames.val frame.instance i.frame := by
      intro scope dn hs hd
      rcases frame_of h hΦ with ⟨h0, rfl⟩ | ⟨frame', scope', dn', i, inst, d, hf, hs', hd', hwi, hΦi,
        -, hfi, -, hsi, hdd, hda⟩
      · obtain ⟨root, hr, hrs, -⟩ := root_at h
        rw [h0, hr] at hframe
        obtain rfl := Option.some.inj hframe
        rw [hrs] at hs
        obtain rfl := Option.some.inj hs
        simp [definitionOf] at hd
      · rw [hframe] at hf
        obtain rfl := Option.some.inj hf
        rw [hs] at hs'
        obtain rfl := Option.some.inj hs'
        rw [hd] at hd'
        obtain rfl := Option.some.inj hd'
        obtain ⟨inst', dn', d', hii⟩ := instance_is h hwi
        have hsame := hii.at'
        rw [hfi] at hsame
        obtain rfl := Option.some.inj hsame
        have hsame := hii.scope
        rw [hsi] at hsame
        obtain rfl : dn = dn' := by simpa using hsame
        have hsame := hii.isOf
        rw [hdd] at hsame
        obtain rfl := Option.some.inj hsame
        obtain ⟨D, hDn, hD⟩ := written_definition hP hdd
        refine ⟨i, inst, d, D, hΦi, hwi, hii, countAt_of hda, countAt_of hii.atFrame, hda, ?_, hD,
          instance_frame hwi hii⟩
        unfold Meaning.Program.definitionOf
        rw [hii.index]
        exact hDn
    -- what is read with demand, here or before, means what it is written for
    have hat : ∀ (n : Nat) (e1 : Entry) (r1 : List (Place × Bool)), n ≤ i →
        answer.entries.val[n]? = some e1 →
        readPlaces answer.entries.val e1.reads.val = r1.map (fun r => (some r.1, r.2)) →
        ∀ (f : Usize) Φ', WrittenFrame p request answer.frames.val f Φ' →
        ∀ (a : Usize) (t : Meaning.Term), ((⟨f, a⟩ : Place), true) ∈ r1 →
        WrittenTerm p (countAt p answer.frames.val f) a t →
        Means p request answer.frames.val P σ Φ' (analysisAt answer.entries.val) ⟨f, a⟩ t := by
      intro n e1 r1 hn1 he1 hr1 f Φ' hΦ' a t hq hw
      obtain ⟨j, e', hj, he', hp⟩ := demanded_entry h.isAnswer he1 hr1 hq
      have := ih j (by omega) e' he' Φ' (by rw [hp]; exact hΦ') t (by rw [hp]; exact hw)
      rwa [hp] at this
    have hanywhere := hat i e reads (Nat.le_refl _) he hreads
    -- the owner that a term is
    have howner : ∀ (n : Nat) (e1 : Entry) (r1 : List (Place × Bool)), n ≤ i →
        answer.entries.val[n]? = some e1 →
        readPlaces answer.entries.val e1.reads.val = r1.map (fun r => (some r.1, r.2)) →
        ∀ (f : Usize) Φ', WrittenFrame p request answer.frames.val f Φ' →
        ∀ (a : Usize) (t : Meaning.Term), ((⟨f, a⟩ : Place), true) ∈ r1 →
        WrittenTerm p (countAt p answer.frames.val f) a t → ∀ path, OwnerSpells p a path →
        (∃ w i', instanceOf (analysisAt answer.entries.val ⟨f, a⟩) = some w ∧
          WrittenInstance p request answer.frames.val w i' ∧
          Meaning.Evaluates P σ Φ' t (.value (.instance i'))) ∨
        (instanceOf (analysisAt answer.entries.val ⟨f, a⟩) = none ∧ ∃ r,
          WrittenOut p request answer.frames.val (analysisAt answer.entries.val ⟨f, a⟩).outcome
            (.veto r) ∧ Meaning.Evaluates P σ Φ' t (.veto r)) := by
      intro n e1 r1 hn1 he1 hr1 f Φ' hΦ' a t hq hw path hspells
      obtain ⟨⟨on, hon, hol, hof⟩, -⟩ := hspells
      obtain ⟨o, ho, hev⟩ := hat n e1 r1 hn1 he1 hr1 f Φ' hΦ' a t hq hw
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he1 hr1 hq
      have hinst := fun v => place_instance h (List.mem_of_getElem? he') (by rw [hp]; exact hon)
        hol hof (v := v)
      rw [hp] at hinst
      unfold instanceOf
      cases hout : (analysisAt answer.entries.val ⟨f, a⟩).outcome with
      | veto r =>
        rw [hout] at ho
        have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
        obtain ⟨r', rfl⟩ := this
        exact .inr ⟨rfl, r', ho, hev⟩
      | value v =>
        obtain ⟨w, rfl⟩ := hinst v hout
        rw [hout] at ho
        cases ho with
        | value hv =>
          cases hv with
          | instance' hwi => exact .inl ⟨w, _, rfl, hwi, hev⟩
    -- what depends on the scales of units for an owner
    have hscaled : ∀ (n : Nat) (e1 : Entry) (r1 : List (Place × Bool)), n ≤ i →
        answer.entries.val[n]? = some e1 →
        readPlaces answer.entries.val e1.reads.val = r1.map (fun r => (some r.1, r.2)) →
        ∀ (F : Usize) us w i' d, WrittenInstance p request answer.frames.val w i' →
        OwnedBy p answer.frames.val w d → ∀ (f : (Usize → ℚ) → Out)
        (g : (Nat → ℚ) → Option Meaning.Outcome),
        (scaled p (analysisAt answer.entries.val) d F us w f).2 ⊆ r1 →
        (∀ s s', (∀ u : Usize, s u = s' u.val) → ∃ o, g s' = some o ∧
          WrittenOut p request answer.frames.val (f s) o) →
        ∃ o, WrittenOut p request answer.frames.val
          (scaled p (analysisAt answer.entries.val) d F us w f).1.outcome o ∧
          Meaning.Scaled P σ F.val (some i') (us.map (·.val)) g o := by
      intro n e1 r1 hn1 he1 hr1 F us w i' d hwi hod f g hsub hfg
      obtain ⟨wf, dn', definition', hii⟩ := instance_is h hwi
      obtain ⟨wf', wscope, hwf', hws, hwd⟩ := hod
      rw [hii.at'] at hwf'
      obtain rfl := Option.some.inj hwf'
      have hwscope : scopeAt p wf = some wscope := hws
      rw [hii.scope] at hwscope
      obtain rfl := Option.some.inj hwscope
      obtain rfl : dn' = d := by simpa [definitionOf] using hwd
      have hterms := scale_terms hP hwi hii F (dynamicUnits p F us)
      rw [dynamics_means hP] at hterms
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hterms
      unfold scaled at hsub ⊢
      simp only at hsub ⊢
      obtain ⟨os, o, hwk, hst, hwo⟩ := strict_means (p := p) (request := request)
        (frames := answer.frames.val) (walks_walk (P := P) (σ := σ))
        (rs := (scalePlaces p dn' F (dynamicUnits p F us) w).map (analysisAt answer.entries.val))
        (ts := P.scaleTerms F.val (P.dynamics F.val (us.map (·.val))) i') (by simpa using hlen)
        (fun m b x hb hx hbefore => by
          rw [List.getElem?_map] at hb
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
          have hdem := demanded_read (by simp) hq hbefore
          obtain ⟨hm1, rfl⟩ := List.getElem?_eq_some_iff.mp hq
          obtain ⟨hm2, rfl⟩ := List.getElem?_eq_some_iff.mp hx
          obtain ⟨hwfr, hwt⟩ := hget m hm1 hm2
          exact hat n e1 r1 hn1 he1 hr1 _ _ hwfr _ _ (hsub hdem) hwt)
        (f := fun vs => f (scaleOf p F (dynamicUnits p F us) vs))
        (g := fun ws => g (P.scale F.val (P.dynamics F.val (us.map (·.val))) ws))
        (fun vs ws hvw _ _ => hfg _ _ fun u => by
          rw [scale_means hP F (dynamicUnits p F us) hvw u, dynamics_means hP])
      exact ⟨o, hwo, .scales hwk hst⟩
    have hread := hanywhere e.place.frame Φ hΦ
    -- what the variables of the frame are bound to
    have hbinds : frame.variables.val.length = Φ.bound.length ∧
        ∀ (k : Nat) b ℓ, frame.variables.val[k]? = some b → Φ.bound[k]? = some ℓ →
          WrittenThunk p request answer.frames.val (bound b) ℓ := by
      generalize hφ : e.place.frame = φ at hΦ
      cases hΦ with
      | top =>
        obtain ⟨root, hr, -, -, -, hv⟩ := h.isAnswer.root.root
        rw [hφ] at hframe
        have hframe' : answer.frames.val[0]? = some frame := hframe
        rw [hr] at hframe'
        obtain rfl := Option.some.inj hframe'
        rw [hv]
        exact ⟨rfl, fun k b ℓ hb => by simp at hb⟩
      | mk hf _ _ _ _ _ hlen hvars =>
        rw [hφ, hf] at hframe
        obtain rfl := Option.some.inj hframe
        exact ⟨hlen, hvars⟩
      | provider hf _ _ _ _ _ _ _ hlen hvars =>
        rw [hφ, hf] at hframe
        obtain rfl := Option.some.inj hframe
        exact ⟨hlen, hvars⟩
    -- a thunk has the outcome of what it is written for
    have hforces : ∀ x ℓ, WrittenThunk p request answer.frames.val x ℓ →
        (∀ q ∈ (force (analysisAt answer.entries.val) x).2, q ∈ reads) →
        ∃ o, WrittenOut p request answer.frames.val
          (force (analysisAt answer.entries.val) x).1.outcome o ∧ Meaning.Forces P σ ℓ o := by
      intro x ℓ hx hsub
      cases hx with
      | ready hv => exact ⟨_, .value hv, .ready⟩
      | @place pl Φ' t' hwf hwt =>
        obtain ⟨o, ho, hev⟩ := hanywhere pl.frame Φ' hwf pl.term t' (hsub _ (by simp [force])) hwt
        exact ⟨o, ho, .term hev⟩
    have hboolAt : ∀ (f a : Usize), ((⟨f, a⟩ : Place), true) ∈ reads →
        HasKind p a .Boolean → ∀ v,
        (analysisAt answer.entries.val ⟨f, a⟩).outcome = .value v → ∃ b, v = .boolean b := by
      intro f a hq hk v hv
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      refine boolean_value h (List.mem_of_getElem? he') (by rw [hp]; exact hk) ?_
      rw [hp]; exact hv
    have hbool : ∀ (a : Usize), ((⟨e.place.frame, a⟩ : Place), true) ∈ reads →
        HasKind p a .Boolean → ∀ v,
        (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome = .value v →
        ∃ b, v = .boolean b := by
      intro a hq hk v hv
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      refine boolean_value h (List.mem_of_getElem? he') (by rw [hp]; exact hk) ?_
      rw [hp]; exact hv
    have hty := (premises_term h.premises hn).2.2.2
    -- the offset of the request
    have hoffset : (offsetOf request.instant).val = σ.instant.offset := by
      rw [← hσ.1, offset_means]
    have hvalid := offset_valid h.instant_valid
    -- the amounts among operands
    have hamounts : ∀ {ps : List Place} {vs : List Val},
        (∀ v ∈ vs, ∃ a ∈ ps.map (analysisAt answer.entries.val), a.outcome = .value v) →
        ∀ v ∈ vs, AmountFits v := by
      intro ps vs hfrom v hv
      obtain ⟨a, ha, hav⟩ := hfrom v hv
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
      exact amount_fits h hav
    -- operands, in this frame
    have hoperands : ∀ (es : alloc.vec.Vec Usize) (ts : List Meaning.Term),
        es.val.length = ts.length →
        (∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
          WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) →
        primitiveReads (analysisAt answer.entries.val) (es.val.map (⟨e.place.frame, ·⟩)) ⊆ reads →
        ∀ {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome},
        (∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
          (∀ v ∈ vs, AmountFits v) →
          (strict ((es.val.map (⟨e.place.frame, ·⟩)).map (analysisAt answer.entries.val)) f).outcome
            = f vs → ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) →
        ∃ os o, Meaning.Walks P σ (ts.map fun t => (Φ, t)) os ∧ Meaning.Strict g os o ∧
          WrittenOut p request answer.frames.val
            (strict ((es.val.map (⟨e.place.frame, ·⟩)).map (analysisAt answer.entries.val))
              f).outcome o := by
      intro es ts hlen hw hsub f g hfg
      refine strict_means (walks_walk (P := P) (σ := σ)) (by simpa using hlen)
        (fun n b t hb ht hbefore => ?_) (fun vs ws hvw hfrom => hfg vs ws hvw (hamounts hfrom))
      rw [List.getElem?_map] at hb
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hdem := demanded_read (by simp) hq hbefore
      rw [List.getElem?_map] at hq ht
      obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨t, ht', rfl⟩ := Option.map_eq_some_iff.mp ht
      exact hread a t (hsub hdem) (hw n a t ha' ht')
    have hfresh : ∀ (F : Usize) (owner : Option Usize) (w : Option Meaning.Instance),
        (∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w)) →
        ∀ (op : Meaning.Operator) vs ws,
        List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
        (∀ v ∈ vs, AmountFits v) →
        Specification.measured F owner (applyBases (writtenOperator op) vs) ≠
          .veto (.missing ∅) →
        ∃ o, Meaning.measured F.val w (Meaning.applied precision op ws) = some o ∧
          WrittenOut p request answer.frames.val
            (Specification.measured F owner (applyBases (writtenOperator op) vs)) o := by
      intro F owner w hw op vs ws hvw hfits hne
      obtain ⟨o, ho, hwo⟩ := apply_means (op := op) hvw hfits (by
        intro hm
        rw [hm] at hne
        exact hne rfl)
      rw [ho]
      exact measured_means hw hwo hne
    have htotal : ∀ (F : Usize) (owner : Option Usize) (w : Option Meaning.Instance),
        (∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w)) →
        ∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
        Specification.measured F owner (foldOut .Add (.number 0) (vs.map Specification.base)) ≠
          .veto (.missing ∅) →
        ∃ o, Meaning.measured F.val w
            (Meaning.fold precision .add (.number 0) (ws.map Meaning.base)) = some o ∧
          WrittenOut p request answer.frames.val (Specification.measured F owner
            (foldOut .Add (.number 0) (vs.map Specification.base))) o := by
      intro F owner w hw vs ws hvw hne
      obtain ⟨o, ho, hwo⟩ := fold_means (op := .add) (.inl rfl) (bases_means hvw) .number (by
        intro hm
        rw [show foldOut .Add _ _ = _ from hm] at hne
        exact hne rfl)
      rw [ho]
      exact measured_means hw hwo hne
    have hmadeOwner : ∀ {op es a m}, MadeTyped p op es (some a) m →
        ∃ path, OwnerSpells p a path := by
      intro op es a m hm
      have horig : OriginOf p (some a) m.owned := by
        unfold MadeTyped at hm
        split at hm
        · exact hm.2.2
        · exact hm.2.2
        · rcases hm with ⟨-, hno, -⟩ | ⟨-, -, ho⟩
          · cases hno
          · exact ho
      obtain ⟨path, -, hs⟩ := horig
      exact ⟨path, hs⟩
    -- a list operator with a body
    have heach : ∀ (operator : ListOperator) (elist ebody escope : Usize) t b,
        node.term = .Each ⟨operator, elist, ebody, escope⟩ →
        WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t →
        WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b →
        (∃ r, WrittenOut p request answer.frames.val
          (analysisAt answer.entries.val e.place).outcome (.veto r) ∧
          Meaning.Evaluates P σ Φ t (.veto r)) ∨
        ∃ es ls ks, Meaning.Evaluates P σ Φ t (.value (.list ls)) ∧
          WrittenValue p request answer.frames.val (.list es) (.list ls) ∧
          ks.length = ls.length ∧
          (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
            WrittenFrame p request answer.frames.val k (Φ.extend ℓ) ∧
            countAt p answer.frames.val k = countAt p answer.frames.val e.place.frame) ∧
          (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
            ((⟨k, ebody⟩ : Place), true) ∈ reads →
            Means p request answer.frames.val P σ (Φ.extend ℓ)
              (analysisAt answer.entries.val) ⟨k, ebody⟩ b) ∧
          (∀ {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome},
            primitiveReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩)) ⊆ reads →
            (∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
              (∀ v ∈ vs, AmountFits v) →
              (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f).outcome
                = f vs → ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) →
            ∃ os o, Meaning.Walks P σ (ls.map fun ℓ => (Φ.extend ℓ, b)) os ∧
              Meaning.Strict g os o ∧ WrittenOut p request answer.frames.val
                (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val))
                  f).outcome o) ∧
          analysisAt answer.entries.val e.place =
            dependent (analysisAt answer.entries.val ⟨e.place.frame, elist⟩)
              (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).1 ∧
          reads = (⟨e.place.frame, elist⟩, true) ::
            (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2 ∧
          (∃ ln : Node, OperatorTyped p operator ln.ty ebody node.ty) ∧
          frame.variables.val.length = (variablesOf p node.scope).length ∧
          (variablesOf p escope).length = (variablesOf p node.scope).length + 1 ∧
          (match operator with
            | .Find y => HasScope p y escope ∧ ∃ node' k, p.terms.val[y.val]? = some node' ∧
                node'.term = .Binder k ∧ k.val = (variablesOf p node.scope).length
            | .Sum (.Loose family) => family.val < p.families.val.length
            | .Sum (.Owned family o) => family.val < p.families.val.length ∧
                HasScope p o node.scope
            | _ => True) ∧
          ∃ scope, p.scopes.val[node.scope.val]? = some scope ∧
            ∃ dn, definitionOf scope = some dn := by
      intro operator elist ebody escope t b hterm hwl hwb
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp hrule
      simp only [Typed, hterm] at hty
      obtain ⟨ln, hln, hll, -, -, hot⟩ := hty
      obtain ⟨⟨dn, hdn, hbs⟩, -, -, hvl, hfind⟩ := hsp
      unfold Rule EachRule at hrule
      simp only at hrule
      have hq : ((⟨e.place.frame, elist⟩ : Place), true) ∈ reads := by
        split at hrule
        · obtain ⟨ks, -, -, hr⟩ := hrule; rw [hr]; simp
        · rw [hrule.2]; simp
      obtain ⟨o, ho, hev⟩ := hread _ _ hq hwl
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      have hislist := fun v => place_list h (List.mem_of_getElem? he') (by rw [hp]; exact hln)
        hll (v := v)
      rw [hp] at hislist
      cases hout : (analysisAt answer.entries.val ⟨e.place.frame, elist⟩).outcome with
      | veto r =>
        rw [hout] at ho hrule
        simp only at hrule
        have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
        obtain ⟨r', rfl⟩ := this
        refine .inl ⟨r', ?_, hev⟩
        rw [hrule.1, hout]
        exact ho
      | value v =>
        obtain ⟨es, rfl, hesl⟩ := hislist v hout
        rw [hout] at ho hrule
        simp only at hrule
        obtain ⟨ks, ⟨hkl, hkf⟩, ha, hr⟩ := hrule
        cases ho with
        | value hv =>
          cases hv with
          | @list _ ls hl hel =>
            -- the frames of the elements
            have hframes : ∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
                WrittenFrame p request answer.frames.val k (Φ.extend ℓ) ∧
                countAt p answer.frames.val k = countAt p answer.frames.val e.place.frame := by
              intro j k ℓ hk hℓ
              have hje : j < es.length := by
                have := (List.getElem?_eq_some_iff.mp hk).1; omega
              have hex := List.getElem?_eq_getElem hje
              obtain ⟨u, hu⟩ : ∃ u : Usize, u.val = j :=
                ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
              subst hu
              obtain ⟨f, caller, hf, hcaller, hfs, hfi, -, hfimp, -, x, hfv, hfx⟩ :=
                hkf u k _ hk hex
              rw [hframe] at hcaller
              obtain rfl := Option.some.inj hcaller
              have hbsc : scopeAt p f = some (.Body e.place.term dn) := by
                unfold scopeAt
                rw [hfs]
                exact hbs
              have hsc' : scopeAt p frame = some scope := by
                unfold scopeAt
                rw [hscope]
                exact hsc
              obtain ⟨_, _, d, D, _, _, hii, hcount, -, hda, -⟩ := hin hsc' hdn
              refine ⟨written_extend hΦ hframe hsc' hdn (fun root hr' => ?_) hf hbsc hfi hfimp hfv
                (by rw [hfx]; exact hel _ _ _ hex hℓ), ?_⟩
              · obtain ⟨root', hr'', hrs, -⟩ := root_at h
                rw [hr''] at hr'
                obtain rfl := Option.some.inj hr'
                exact hrs
              · rw [hcount]
                exact countAt_of (definitionAt_scope hf hbsc rfl hii.isOf)
            have hkll : ks.length = ls.length := hkl.trans hl
            have hlistv : WrittenValue p request answer.frames.val (.list es) (.list ls) :=
              .list hl hel
            -- the bodies
            have hbody : ∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
                ((⟨k, ebody⟩ : Place), true) ∈ reads →
                Means p request answer.frames.val P σ (Φ.extend ℓ)
                  (analysisAt answer.entries.val) ⟨k, ebody⟩ b := by
              intro j k ℓ hk hℓ hm
              obtain ⟨hwf, hc⟩ := hframes j k ℓ hk hℓ
              exact hanywhere k _ hwf _ _ hm (by rw [hc]; exact hwb)
            have hwalk : ∀ {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome},
                primitiveReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩)) ⊆ reads →
                (∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
                  (∀ v ∈ vs, AmountFits v) →
                  (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f).outcome
                    = f vs → ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) →
                ∃ os o, Meaning.Walks P σ (ls.map fun ℓ => (Φ.extend ℓ, b)) os ∧
                  Meaning.Strict g os o ∧ WrittenOut p request answer.frames.val
                    (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val))
                      f).outcome o := by
              intro f g hsubset hfg
              refine strict_means (walks_walk (P := P) (σ := σ)) (by simp [hkll])
                (fun n x y hx hy hbefore => ?_)
                (fun vs ws hvw hfrom => hfg vs ws hvw (hamounts hfrom))
              rw [List.getElem?_map] at hx
              obtain ⟨q, hqq, rfl⟩ := Option.map_eq_some_iff.mp hx
              have hdem := demanded_read (by simp) hqq hbefore
              rw [List.getElem?_map] at hqq hy
              obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
              obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
              exact hbody n k ℓ hk hℓ (hsubset hdem)
            have hcountv : frame.variables.val.length = (variablesOf p node.scope).length := by
              obtain ⟨scope', hok⟩ := h.framesOk.each _ frame hframe
              rw [← hscope]
              exact hok.bounds.count
            exact .inr ⟨es, ls, ks, hev, hlistv, hkll, hframes, hbody, hwalk, ha, hr, ⟨ln, hot⟩,
              hcountv, hvl, hfind, ⟨scope, hsc, dn, hdn⟩⟩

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
    | ratio hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .ratio⟩
      rw [hrule.1]
      exact .value .ratio
    | text hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .text⟩
      rw [hrule.1]
      exact .value .text
    | date hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      refine ⟨_, ?_, .date⟩
      rw [hrule.1, ← hoffset, ← placed_date_means]
      exact .value (.date (placedDate_valid hty.2 hvalid))
    | time hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .time⟩
      rw [hrule.1, ← hoffset, ← placed_time_means]
      exact .value .time
    | instant hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .instant⟩
      rw [hrule.1, ← hσ.1]
      exact .value (.date h.instant_valid)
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
      | missing _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | computation _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | invalidData _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | user => exact ⟨_, .value .boolean, .isVeto hev⟩
    | self hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      rw [← hscope] at hsc
      obtain ⟨dn, hdn⟩ := Option.ne_none_iff_exists'.mp hsp
      obtain ⟨i, inst, d, D, hΦi, hwi, -⟩ := hin hsc hdn
      rw [hterm] at hrule
      obtain ⟨frame', hf', ha, -⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [Means, ha]
      exact ⟨_, .value (.instance' hwi), .self hΦi⟩
    | implicit hn' hterm =>
      rename_i node' g
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', b, hf', hb, hfollow⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      have hbi := binding_is h hP hΦ hframe hb
      cases b with
      | Place pl =>
        obtain ⟨ha, hr⟩ := hfollow
        cases hbind : Φ.binding P g.val with
        | none => rw [hbind] at hbi; exact absurd hbi id
        | some x =>
          obtain ⟨Φ', t⟩ := x
          rw [hbind] at hbi
          obtain ⟨o, ho, hev⟩ := hanywhere pl.frame Φ' hbi.1 pl.term t (by rw [hr]; simp) hbi.2
          rw [Means, ha]
          exact ⟨o, ho, .implicit hbind hev⟩
      | Root =>
        obtain ⟨imp, hg, ha, hr⟩ := hfollow
        cases hbind : Φ.binding P g.val with
        | some x => rw [hbind] at hbi; exact absurd hbi id
        | none =>
          obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hP.implicits
          obtain ⟨hgl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
          have hgt := List.getElem?_eq_getElem (l := P.implicits) (i := g.val) (by omega)
          have hwt := hget g.val hgl (by omega)
          have hcount : countAt p answer.frames.val 0#usize = 0 := by
            obtain ⟨root, hr', hrs, -⟩ := root_at h
            unfold scopeAt at hrs
            simp only [countAt, definitionAt, hr', hrs, definitionOf, Option.bind_eq_bind,
              Option.bind_some, Option.bind_none]
          obtain ⟨o, ho, hev⟩ := hanywhere 0#usize .root .top
            (p.implicits.val[g.val]).root _ (by rw [hr]; simp)
            (by rw [hcount]; exact hwt)
          rw [Means, ha]
          exact ⟨o, ho, .rootBinding hbind hgt hev⟩
    | parameter hn' hterm hl =>
      rename_i node' l
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      obtain ⟨definition, hsd, -⟩ := hsp
      rw [← hscope] at hsc hsd
      obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
        unfold scopeDefinition at hsd
        simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
        obtain ⟨dn, hdn, -⟩ := hsd
        exact ⟨dn, hdn⟩
      obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ := hin hsc hdn
      rw [hcount] at hl
      obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hii.atFrame] at hdef'
      obtain rfl := Option.some.inj hdef'
      have hx := List.getElem?_eq_getElem hl
      have hf : f = ((d.parameters.val[l.val]).label, (d.parameters.val[l.val]).declared,
          (d.parameters.val[l.val]).term) := by
        unfold fields at hfield
        rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hx] at hfield
        exact (Option.some.inj hfield).symm
      subst hf
      obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hii.isOf
      obtain ⟨⟨node', hn', -, hterm'⟩, -⟩ := hparams l _ hx
      obtain ⟨o, ho, hev⟩ := hanywhere frame.instance i.frame hfi _ _ (by rw [hr]; simp)
        (.own hn' hterm')
      rw [Means, ha]
      exact ⟨o, ho, parameter_anywhere (Φ := i.frame) hΦi.symm hev⟩
    | result hn' hterm hl =>
      rename_i node' l r
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      obtain ⟨definition, hsd, -⟩ := hsp
      rw [← hscope] at hsc hsd
      obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
        unfold scopeDefinition at hsd
        simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
        obtain ⟨dn, hdn, -⟩ := hsd
        exact ⟨dn, hdn⟩
      obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ := hin hsc hdn
      rw [hcount] at hl
      obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hii.atFrame] at hdef'
      obtain rfl := Option.some.inj hdef'
      unfold fields at hfield
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hfield
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hfield
      rw [List.length_map, hl, Nat.add_sub_cancel_left] at ho
      obtain ⟨q, hq, -, hw⟩ := written_result hD ho
      obtain ⟨o', ho', hev⟩ := hanywhere frame.instance i.frame hfi o.body q.body
        (by rw [hr]; simp) (by rw [hcounti]; exact hw)
      rw [Means, ha]
      exact ⟨o', ho', .result hΦi hPD hq hev⟩
    | binder hn' hterm =>
      rename_i node' k
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', b, hf', hb, hforce⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      obtain ⟨hlen, hvars⟩ := hbinds
      have hk := (List.getElem?_eq_some_iff.mp hb).1
      have hv := List.getElem?_eq_getElem (l := Φ.bound) (i := k.val) (by omega)
      have ha := congrArg Prod.fst hforce
      have hr := congrArg Prod.snd hforce
      simp only at ha hr
      obtain ⟨o, ho, hf⟩ := hforces _ _ (hvars k.val b _ hb hv) (fun q hq => by rw [hr]; exact hq)
      rw [Means, ha]
      exact ⟨o, ho, .binder hv hf⟩
    | quantity hn' hterm hown =>
      rename_i node' q
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      unfold Rule QuantityRule at hrule
      simp only [hown] at hrule
      rw [Means, hrule.1]
      refine ⟨_, ?_, .quantity .nobody (.literals rfl)⟩
      have hs := scale_means (p := p) (request := request) hP (frames := answer.frames.val) q.family
        [] .nil q.unit
      simp only [constant]
      rw [hs]
      exact inUnit_means fun _ => .measure
    | owned hn' hterm hown hw =>
      rename_i node' q a t
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      obtain ⟨m, -, -, -, -, horig⟩ := hty
      rw [hown] at horig
      obtain ⟨path, -, hspells⟩ := horig
      unfold Rule QuantityRule at hrule
      simp only [hown] at hrule
      have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
        split at hrule
        · rw [hrule.2]; simp
        · obtain ⟨_, -, hh⟩ := hrule
          have := congrArg Prod.snd hh
          simp only [headed] at this
          rw [this]; simp
      rcases howner i e reads (Nat.le_refl _) he hreads _ _ hΦ a t hq hw path hspells with
        ⟨w, i', hsome, hwi, hev⟩ | ⟨hnone, r, hwo, hev⟩
      · rw [hsome] at hrule
        simp only at hrule
        obtain ⟨d, hod, hh⟩ := hrule
        have ha := congrArg Prod.fst hh
        have hr := congrArg Prod.snd hh
        simp only [headed] at ha hr
        obtain ⟨o, ho, hsc⟩ := hscaled i e reads (Nat.le_refl _) he hreads q.family [q.unit] w i' d
          hwi hod (fun scale => Specification.inUnit q.family (some w) (rational q.number)
            (scale q.unit))
          (fun scale => some (Meaning.inUnit q.family.val (some i') (rational q.number)
            (scale q.unit.val)))
          (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
          (fun s s' hss => ⟨_, rfl, by rw [hss]; exact inUnit_means fun _ => .owned hwi⟩)
        rw [Means, ha, Provenance.dependent_outcome]
        exact ⟨o, ho, .quantity (.somebody hev) hsc⟩
      · rw [hnone] at hrule
        simp only at hrule
        rw [Means, hrule.1]
        exact ⟨_, hwo, .noQuantity (.unknown hev)⟩
    | magnitude hn' hterm hw =>
      rename_i node' m t
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      obtain ⟨-, mn, mt, hmn, hmt, -⟩ := hty
      unfold Rule MagnitudeRule at hrule
      simp only at hrule
      have hq : ((⟨e.place.frame, m.measure⟩ : Place), true) ∈ reads := by
        split at hrule
        · obtain ⟨_, -, hh⟩ := hrule
          have := congrArg Prod.snd hh
          simp only [headed] at this
          rw [this]; simp
        · have := congrArg Prod.snd hrule
          simp only [headed] at this
          rw [this]; simp
        · rw [hrule.2]; simp
      obtain ⟨o, ho, hev⟩ := hread _ _ hq hw
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      have hmeas := fun v => place_measure h (List.mem_of_getElem? he') (by rw [hp]; exact hmn)
        hmt (v := v)
      rw [hp] at hmeas
      cases hout : (analysisAt answer.entries.val ⟨e.place.frame, m.measure⟩).outcome with
      | veto r =>
        rw [hout] at ho hrule
        simp only at hrule
        have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
        obtain ⟨r', rfl⟩ := this
        rw [Means, hrule.1, hout]
        exact ⟨_, ho, .noMagnitude hev⟩
      | value v =>
        obtain ⟨q, F, ow, rfl⟩ := hmeas v hout
        rw [hout] at ho hrule
        cases ho with
        | value hv =>
          cases hv with
          | measure =>
            simp only at hrule
            have ha := congrArg Prod.fst hrule
            simp only [headed] at ha
            rw [Means, ha, Provenance.dependent_outcome]
            refine ⟨_, ?_, .magnitude hev (.literals rfl)⟩
            have hs := scale_means (p := p) (request := request) hP (frames := answer.frames.val)
              m.family [] .nil m.unit
            simp only [constant]
            rw [hs]
            exact magnitudeIn_means
          | owned hwi =>
            rename_i w i'
            simp only at hrule
            obtain ⟨d, hod, hh⟩ := hrule
            have ha := congrArg Prod.fst hh
            have hr := congrArg Prod.snd hh
            simp only [headed] at ha hr
            obtain ⟨o, ho, hsc⟩ := hscaled i e reads (Nat.le_refl _) he hreads m.family [m.unit] w
              i' d hwi hod (fun scale => Specification.magnitudeIn q (scale m.unit))
              (fun scale => some (Meaning.magnitudeIn q (scale m.unit.val)))
              (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
              (fun s s' hss => ⟨_, rfl, by rw [hss]; exact magnitudeIn_means⟩)
            rw [Means, ha, Provenance.dependent_outcome]
            exact ⟨o, ho, .magnitude hev hsc⟩
    | keep hn' hterm hlen hw =>
      rename_i node' es op j ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      unfold Rule SizedRule at hrule
      simp only at hrule
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only at ha hr
      have hne := h.named hmem
      rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha] at hne
      obtain ⟨os, o, hwk, hs, ho⟩ := hoperands es ts hlen hw
        (by rw [hr])
        (f := applySized (writtenOperator op) (.Keep j) none)
        (g := Meaning.kept' precision op j.val)
        (fun vs ws hvw hfits hout => by
          rw [hout] at hne
          unfold applySized at hne ⊢
          unfold Meaning.kept'
          simp only at hne ⊢
          obtain ⟨hvl, hvg⟩ := List.forall₂_iff_get.mp hvw
          cases hj : vs[j.val]? with
          | none => rw [hj] at hne; exact absurd rfl hne
          | some v =>
            obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
            have hj' := List.getElem?_eq_getElem (l := ws) (i := j.val) (by omega)
            have hvj := hvg j.val hjl (by omega)
            simp only [List.get_eq_getElem] at hvj
            rw [hj] at hne
            rw [hj']
            generalize vs[j.val] = v at hvj hne ⊢
            generalize ws[j.val] = w at hvj ⊢
            have hkeep : ∀ {F owner w'}, (∀ q, WrittenValue p request answer.frames.val
                (.measure q F owner) (.measure q F.val w')) →
                Specification.measured F owner (applyBases (writtenOperator op) vs) ≠
                  .veto (.missing ∅) →
                ∃ o, Meaning.measured F.val w' (Meaning.applied precision op ws) = some o ∧
                  WrittenOut p request answer.frames.val
                    (Specification.measured F owner (applyBases (writtenOperator op) vs)) o := by
              intro F owner w' hw' hne'
              obtain ⟨o, ho, hwo⟩ := apply_means (op := op) hvw hfits (by
                intro hm
                rw [hm] at hne'
                exact hne' rfl)
              rw [ho]
              exact measured_means hw' hwo hne'
            cases hvj with
            | measure => exact hkeep (fun _ => .measure) hne
            | owned hwi => exact hkeep (fun _ => .owned hwi) hne
            | _ => exact absurd rfl hne)
      rw [Means, ha]
      exact ⟨o, ho, .keep hwk (by rw [hP.precision]; exact hs)⟩
    | fresh hn' hterm hlen hw =>
      rename_i node' es op F ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      unfold Rule SizedRule at hrule
      simp only at hrule
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only at ha hr
      have hne := h.named hmem
      rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha] at hne
      obtain ⟨os, o, hwk, hs, ho⟩ := hoperands es ts hlen hw
        (by rw [hr])
        (f := applySized (writtenOperator op) (.Fresh F none) none)
        (g := fun ws => Meaning.measured F.val none (Meaning.applied precision op ws))
        (fun vs ws hvw hfits hout => hfresh F none none (fun _ => .measure) op vs ws hvw hfits
          (by rw [hout] at hne; exact hne))
      rw [Means, ha]
      exact ⟨o, ho, .fresh .nobody hwk (by rw [hP.precision]; exact hs)⟩
    | freshOwned hn' hterm hlen hwa hw =>
      rename_i node' es op F a' t' ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      obtain ⟨m, -, -, hmade⟩ := hty
      obtain ⟨path, hspells⟩ := hmadeOwner hmade
      unfold Rule SizedRule at hrule
      simp only at hrule
      have hq : ((⟨e.place.frame, a'⟩ : Place), true) ∈ reads := by
        split at hrule
        · rw [hrule.2]; simp
        · have := congrArg Prod.snd hrule
          simp only [headed] at this
          rw [this]; simp
      rcases howner i e reads (Nat.le_refl _) he hreads _ _ hΦ a' t' hq hwa path hspells with
        ⟨w, i', hsome, hwi, hev⟩ | ⟨hnone, r, hwo, hev⟩
      · rw [hsome] at hrule
        simp only at hrule
        have ha := congrArg Prod.fst hrule
        have hr := congrArg Prod.snd hrule
        simp only [headed] at ha hr
        have hne := h.named hmem
        rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha,
          Provenance.dependent_outcome] at hne
        obtain ⟨os, o, hwk, hs, ho⟩ := hoperands es ts hlen hw
          (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
          (f := applySized (writtenOperator op) (.Fresh F (some a')) (some w))
          (g := fun ws => Meaning.measured F.val (some i')
            (Meaning.applied precision op ws))
          (fun vs ws hvw hfits hout => hfresh F (some w) (some i') (fun _ => .owned hwi) op vs ws
            hvw hfits (by rw [hout] at hne; exact hne))
        rw [Means, ha, Provenance.dependent_outcome]
        exact ⟨o, ho, .fresh (.somebody hev) hwk (by rw [hP.precision]; exact hs)⟩
      · rw [hnone] at hrule
        simp only at hrule
        rw [Means, hrule.1]
        exact ⟨_, hwo, .noFresh (.unknown hev)⟩
    | total hn' hterm hop hwl hwb =>
      rename_i node' each F t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rcases heach _ elist ebody escope t b hterm hwl hwb with ⟨r, hwo, hev⟩ |
        ⟨es, ls, ks, hev, hlistv, hkll, hframes, hbody, hwalk, ha, hr, -⟩
      · exact ⟨_, hwo, .noAddends hev⟩
      · have hne := h.named hmem
        rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha,
          Provenance.dependent_outcome] at hne
        obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := sumOut (.Loose F) none)
          (g := fun ws => Meaning.measured F.val none
            (Meaning.fold precision .add (.number 0) (ws.map Meaning.base)))
          (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
          (fun vs ws hvw _ hout => htotal F none none (fun _ => .measure) vs ws hvw
            (by
              change (strict _ _).outcome ≠ _ at hne
              rw [hout] at hne
              exact hne))
        rw [Means, ha, Provenance.dependent_outcome]
        exact ⟨o, hwo, .total hev .nobody hwk (by rw [hP.precision]; exact hst)⟩
    | totalOwned hn' hterm hop hwa hwl hwb =>
      rename_i node' each F a' t' t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rcases heach _ elist ebody escope t b hterm hwl hwb with ⟨r, hwo, hev⟩ |
        ⟨es, ls, ks, hev, hlistv, hkll, hframes, hbody, hwalk, ha, hr, ⟨ln, hot⟩, -⟩
      · exact ⟨_, hwo, .noAddends hev⟩
      · have hne := h.named hmem
        rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha,
          Provenance.dependent_outcome] at hne
        obtain ⟨m, -, -, ⟨path, -, hspells⟩, -⟩ := hot
        simp only [eachOf, sumRule] at ha hr hne
        have hq : ((⟨e.place.frame, a'⟩ : Place), true) ∈ reads := by
          rw [hr]
          split <;> simp [headed]
        rcases howner i e reads (Nat.le_refl _) he hreads _ _ hΦ a' t' hq hwa path hspells with
          ⟨w, i', hsome, hwi, hevo⟩ | ⟨hnone, r, hwo, hevo⟩
        · simp only [hsome, headed] at ha hr hne
          rw [Provenance.dependent_outcome] at hne
          obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := sumOut (.Owned F a') (some w))
            (g := fun ws => Meaning.measured F.val (some i')
              (Meaning.fold precision .add (.number 0) (ws.map Meaning.base)))
            (fun q hq => by
              rw [hr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
            (fun vs ws hvw _ hout => htotal F (some w) (some i') (fun _ => .owned hwi) vs ws hvw
              (by rw [hout] at hne; exact hne))
          rw [Means, ha, Provenance.dependent_outcome, Provenance.dependent_outcome]
          exact ⟨o, hwo, .total hev (.somebody hevo) hwk (by rw [hP.precision]; exact hst)⟩
        · simp only [hnone] at ha hr
          rw [Means, ha, Provenance.dependent_outcome]
          exact ⟨_, hwo, .noTotal hev (.unknown hevo)⟩
    | list hn' hterm hlen hw =>
      rename_i node' es ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      rw [Means, hrule.1]
      refine ⟨_, .value (.list (by simp [hlen]) fun k e' ℓ hk hℓ => ?_), .list⟩
      rw [List.getElem?_map] at hk hℓ
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hℓ
      exact .place hΦ (hw k a b ha hb)
    | end' hn' hterm hw =>
      rename_i node' last a t
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      obtain ⟨ln, hln, hfits⟩ := hty
      unfold Rule EndRule at hrule
      simp only at hrule
      have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by
        split at hrule
        · rw [hrule.2]; simp
        · rw [hrule.2]; simp
      obtain ⟨o, ho, hev⟩ := hread _ _ hq hw
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      have hislist := fun v => place_list h (List.mem_of_getElem? he') (by rw [hp]; exact hln)
        hfits.1 (v := v)
      rw [hp] at hislist
      cases hout : (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome with
      | veto r =>
        rw [hout] at ho hrule
        simp only at hrule
        have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
        obtain ⟨r', rfl⟩ := this
        rw [Means, hrule.1, hout]
        exact ⟨_, ho, .noEnd hev⟩
      | value v =>
        obtain ⟨es, rfl, hesl⟩ := hislist v hout
        rw [hout] at ho hrule
        simp only at hrule
        obtain ⟨ha, hr⟩ := hrule
        cases ho with
        | value hv =>
          cases hv with
          | @list _ ls hl hel =>
            rw [Means, ha, Provenance.dependent_outcome]
            cases hpick : (if last then es.getLast? else es.head?) with
            | none =>
              have hnil : es = [] := by cases last <;> simpa using hpick
              subst hnil
              have : ls = [] := List.length_eq_zero_iff.mp hl.symm
              subst this
              exact ⟨_, .computation .listEmpty, .empty hev⟩
            | some x =>
              rw [hpick] at hr
              simp only at hr
              have hne : es ≠ [] := by rintro rfl; cases last <;> simp at hpick
              have hpos : 0 < es.length := List.length_pos_iff.mpr hne
              obtain ⟨n, hn1, hn2⟩ : ∃ n, es[n]? = some x ∧
                  (if last then ls.getLast? else ls.head?) = ls[n]? := by
                cases last with
                | true =>
                  refine ⟨es.length - 1, ?_, ?_⟩
                  · rw [← List.getLast?_eq_getElem?]; simpa using hpick
                  · rw [hl, ← List.getLast?_eq_getElem?]; rfl
                | false =>
                  refine ⟨0, ?_, ?_⟩
                  · rw [← List.head?_eq_getElem?]; simpa using hpick
                  · rw [← List.head?_eq_getElem?]; rfl
              have hnl := (List.getElem?_eq_some_iff.mp hn1).1
              have hℓ := List.getElem?_eq_getElem (l := ls) (i := n) (by omega)
              obtain ⟨o, ho, hf⟩ := hforces x _ (hel n x _ hn1 hℓ)
                (by rw [hr]; exact fun _ h => List.mem_cons_of_mem _ h)
              exact ⟨o, ho, .end hev (by rw [hn2]; exact hℓ) hf⟩
    | each hn' hterm hop hwl hwb =>
      rename_i node' each op t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rcases heach operator elist ebody escope t b hterm hwl hwb with ⟨r, hwo, hev⟩ |
        ⟨es, ls, ks, hev, hlistv, hkll, hframes, hbody, hwalk, ha, hr, ⟨ln, hot⟩, hcountv, -, hfind,
          scope, hsc, dn, hdn⟩
      · exact ⟨_, hwo, .noList hev⟩
      · have hne := h.named hmem
        rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha,
          Provenance.dependent_outcome] at hne
        rw [Means, ha, Provenance.dependent_outcome]
        cases hop with
            | map =>
              refine ⟨_, .value (.list (by simp [hkll]) fun n x ℓ' hx hℓ' => ?_), .map hev⟩
              rw [List.getElem?_map] at hx hℓ'
              obtain ⟨q, hqq, rfl⟩ := Option.map_eq_some_iff.mp hx
              rw [List.getElem?_map] at hqq
              obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
              obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hℓ'
              obtain ⟨hwf, hc⟩ := hframes n k ℓ hk hℓ
              exact .place hwf (by rw [hc]; exact hwb)
            | filter =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := fun vs => .value (.list (keepElements es vs)))
                (g := Meaning.collect precision .filter ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ _ =>
                  ⟨_, rfl, .value (forall_list (kept_means hvw (list_forall hlistv)))⟩)
              exact ⟨o, hwo, .collect (.inl rfl) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | @sort descending =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := sortOut descending es)
                (g := Meaning.collect precision (.sort descending) ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ _ => ⟨_, rfl, sort_means hlistv hvw⟩)
              exact ⟨o, hwo, .collect (.inr (.inl ⟨_, rfl⟩)) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | @sum kind =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk
                (f := sumOut (.Amount (writtenAmount kind)) none)
                (g := Meaning.collect precision (.sum kind) ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ hout => by
                  refine fold_means (op := .add) (.inl rfl) hvw amount_means fun hmiss => hne ?_
                  change (strict _ _).outcome = _
                  rw [hout]
                  exact hmiss)
              exact ⟨o, hwo, .collect (.inr (.inr (.inl ⟨_, rfl⟩))) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | @product kind =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := fun vs =>
                  if vs = [] then .veto (.computation .ListEmpty) else
                    foldOut .Multiply (amount (writtenAmount kind) 1) vs)
                (g := Meaning.collect precision (.product kind) ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ hout => by
                  unfold Meaning.collect
                  simp only
                  cases hvw with
                  | nil =>
                    exact ⟨_, ite_eq_left rfl, by
                      rw [ite_eq_left rfl]; exact .computation .listEmpty⟩
                  | cons hx hxs =>
                    simp only [reduceCtorEq, ite_false]
                    refine fold_means (op := .multiply) (.inr rfl) (.cons hx hxs) amount_means
                      fun hmiss => hne ?_
                    change (strict _ _).outcome = _
                    rw [hout]
                    rw [ite_eq_right (by simp)]
                    exact hmiss)
              exact ⟨o, hwo, .collect (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | unique =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := Specification.uniqueOut)
                (g := Meaning.collect precision .unique ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ _ => ⟨_, rfl, unique_means hvw⟩)
              exact ⟨o, hwo, .collect (.inr (.inr (.inr (.inr (.inl rfl))))) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | index =>
              obtain ⟨os, o, hwk, hst, hwo⟩ := hwalk (f := Specification.indexOut)
                (g := Meaning.collect precision .index ls)
                (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
                (fun vs ws hvw _ _ => ⟨_, rfl, index_means hvw⟩)
              exact ⟨o, hwo, .collect (.inr (.inr (.inr (.inr (.inr rfl))))) hev hwk
                (by rw [hP.precision]; exact hst)⟩
            | @junction β =>
              obtain ⟨os, o, hwo, hj, hjo⟩ := junction_means (β := β)
                (ps := ks.map (⟨·, ebody⟩)) (ts := ls.map fun ℓ => (Φ.extend ℓ, b))
                (α := analysisAt answer.entries.val) (P := P) (σ := σ) (p := p)
                (request := request) (frames := answer.frames.val) (by simp [hkll])
                (fun n q y hqq hy hm => by
                  rw [List.getElem?_map] at hqq hy
                  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
                  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
                  exact hbody n k ℓ hk hℓ (by rw [hr]; exact List.mem_cons_of_mem _ hm))
                (fun q hqq hm => by
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hqq
                  exact hboolAt k ebody (by rw [hr]; exact List.mem_cons_of_mem _ hm) hot.2)
              exact ⟨o, hwo, .quantifier hev hj hjo⟩
            | @find y =>
              obtain ⟨hys, yn, yk, hyn, hyt, hyk⟩ := hfind
              have hcountv : frame.variables.val.length = (variablesOf p node.scope).length := by
                obtain ⟨scope', hok⟩ := h.framesOk.each _ frame hframe
                rw [← hscope]
                exact hok.bounds.count
              obtain ⟨o, hwo, hf⟩ := find_means (cs := ks.map fun k => (⟨k, ebody⟩, ⟨k, y⟩))
                (ts := ls.map fun ℓ => (Φ.extend ℓ, b, ℓ)) (α := analysisAt answer.entries.val)
                (P := P) (σ := σ) (p := p) (request := request) (frames := answer.frames.val)
                (by simp [hkll])
                (fun n c y' hcc hy => by
                  rw [List.getElem?_map] at hcc hy
                  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hcc
                  obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
                  refine ⟨fun hm => ⟨hbody n k ℓ hk hℓ (by rw [hr]; exact List.mem_cons_of_mem _ hm),
                    hboolAt k ebody (by rw [hr]; exact List.mem_cons_of_mem _ hm) hot.2⟩,
                    fun hm => ?_⟩
                  obtain ⟨hwf, hc⟩ := hframes n k ℓ hk hℓ
                  obtain ⟨o, ho, hev'⟩ := hanywhere k _ hwf y (.binder yk.val)
                    (by rw [hr]; exact List.mem_cons_of_mem _ hm) (.binder hyn hyt)
                  refine ⟨o, ho, ?_⟩
                  have hbound : (Φ.extend ℓ).bound[yk.val]? = some ℓ := by
                    have hidx : yk.val = Φ.bound.length := by
                      rw [hyk, ← hcountv]
                      exact hbinds.1
                    have hne : Φ ≠ .root := by
                      rintro rfl
                      rw [← hscope] at hsc
                      rcases frame_of h hΦ with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hin', _⟩
                      · obtain ⟨root, hr', hrs, -⟩ := root_at h
                        rw [h0, hr'] at hframe
                        obtain rfl := Option.some.inj hframe
                        unfold scopeAt at hrs
                        rw [hsc] at hrs
                        obtain rfl := Option.some.inj hrs
                        simp [definitionOf] at hdn
                      · simp [Meaning.Frame.inst] at hin'
                    cases Φ with
                    | root => exact absurd rfl hne
                    | mk i ρ =>
                      rw [hidx]
                      simp [Meaning.Frame.extend, Meaning.Frame.bound]
                    | provider i ρ =>
                      rw [hidx]
                      simp [Meaning.Frame.extend, Meaning.Frame.bound]
                  cases hev' with
                  | binder hb' hfo =>
                    rw [hbound] at hb'
                    cases hb'
                    exact hfo)
              exact ⟨o, hwo, .find hev hf⟩
    | project hn' hterm hw =>
      rename_i node' a label ds t
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      obtain ⟨⟨operand, hop, hol, hof⟩, -⟩ := hty
      unfold Rule ProjectRule at hrule
      simp only at hrule
      split at hrule
      · next hnone =>
        obtain ⟨ha, hr⟩ := hrule
        have hq : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads := by rw [hr]; simp
        obtain ⟨o, ho, hev⟩ := hread _ _ hq hw
        rw [Means, ha]
        cases o with
        | veto r => exact ⟨_, ho, .noInstance hev⟩
        | value v =>
          generalize hout : (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome = out at ho
          cases ho with
          | value _ =>
            obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
            obtain ⟨w, rfl⟩ := place_instance h (List.mem_of_getElem? he') (by rw [hp]; exact hop)
              hol hof (by rw [hp]; exact hout)
            simp [instanceOf, hout] at hnone
      · next w hsome =>
        obtain ⟨definition, f, hda, hfo, ha, hr⟩ := hrule
        obtain ⟨o, ho, hev⟩ := hread _ _ (by rw [hr]; simp) hw
        have hout := instanceOf_some hsome
        rw [hout] at ho
        cases ho with
        | value hv =>
          cases hv with
          | instance' hwj =>
            rename_i j
            obtain ⟨fj, dj, defj, hij⟩ := instance_is h hwj
            have hsame := hij.atFrame
            rw [hda] at hsame
            obtain rfl := Option.some.inj hsame
            obtain ⟨Dj, hDj, hDw⟩ := written_definition hP hij.isOf
            have hPj : P.definitionOf j = some Dj := by
              unfold Meaning.Program.definitionOf
              rw [hij.index]
              exact hDj
            have hjr := hanywhere w j.frame (instance_frame hwj hij) f.2.2
            rw [Means, ha, Provenance.dependent_outcome]
            rcases written_field hDw hfo with ⟨x, parameter, hx, hfx, hfield⟩ |
              ⟨r, o, hr', hfx, hfield⟩
            · obtain ⟨u, hu⟩ := exists_index definition.parameters
                (List.getElem?_eq_some_iff.mp hx).1
              subst hu
              obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hij.isOf
              obtain ⟨⟨node', hn', -, hterm'⟩, -⟩ := hparams u _ hx
              obtain ⟨o', ho', hev'⟩ := hjr _ (by rw [hr]; simp)
                (by rw [hfx]; exact .own hn' hterm')
              exact ⟨o', ho', .project hev hPj hfield hev'⟩
            · obtain ⟨q, hq, -, hwb⟩ := written_result hDw hr'
              obtain ⟨o', ho', hev'⟩ := hjr _ (by rw [hr]; simp)
                (by rw [countAt_of hda, hfx]; exact hwb)
              exact ⟨o', ho', .project hev hPj hfield
                (.result (Φ := j.frame) rfl hPj hq hev')⟩
    | apply hn' hterm hlen h1 h2 hl hlen' h3 h4 =>
      rename_i node' a args providers
      have hwt : WrittenTerm p (countAt p answer.frames.val e.place.frame) e.place.term
          (.apply a.definition.val a.name.val args providers) :=
        .apply hn' hterm hlen h1 h2 hl hlen' h3 h4
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', w, hf', ha, -, hmade⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      have hpart : (do
          let n ← frame.part
          let part ← request.parts.val[n.val]?
          let child ← part.children.val[a.name.val]?
          child) = frame.part.bind fun m => childOf request m.val a.name.val := by
        cases frame.part <;> rfl
      rw [hpart] at hmade
      rw [Means, ha]
      exact ⟨_, .value (.instance' (.applied hn hterm hframe hmade hΦ hwt)), .apply⟩
    | own hn' hterm =>
      rename_i node' x
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      obtain ⟨parameter', hsp, hpt⟩ := hsp
      rw [← hscope] at hsc
      have hsf : scopeAt p frame = some scope := hsc
      obtain ⟨dn, hdef'⟩ : ∃ dn, scope = .Definition dn := by
        cases scope with
        | Definition d' => exact ⟨d', rfl⟩
        | _ => simp [scopeParameter] at hsp
      subst hdef'
      obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, hdef, hPD, hD, hfi⟩ := hin hsf rfl
      have hdn := hii.isOf
      have hfr : frame.instance = e.place.frame := (own_frame h hframe hsf).1
      have hsame : inst = frame := by
        have := hii.at'
        rw [hfr, hframe] at this
        exact (Option.some.inj this).symm
      subst hsame
      rw [hterm] at hrule
      obtain ⟨frame', definition, parameter, hf', hdef', hx, hrest⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hdef] at hdef'
      obtain rfl := Option.some.inj hdef'
      have hplace : e.place = ⟨e.place.frame, parameter.term⟩ := by
        have hsame : parameter' = parameter := by
          simp only [scopeParameter, hdn, Option.bind_eq_bind, Option.bind_some, hx,
            Option.some.injEq] at hsp
          exact hsp.symm
        change (⟨e.place.frame, e.place.term⟩ : Place) = _
        rw [← hpt, hsame]
      obtain ⟨q, hq, hw⟩ := written_parameter hD hx
      rw [hfr] at hwi hii hfi hcounti
      have hgivenPart : provided request inst x = givenIn request inst.part x := rfl
      have hkey : ∀ key, Specification.KeyOf p request answer.frames.val e.place key ↔
          key = i.path ++ [.label q.label] := by
        intro key
        rw [hplace, key_of h hwi hii hx, hw.label]
      have hgiven := hσ.2 _ _ _ _ x parameter hii.part hdn hx
      rw [hw.label] at hgiven
      have hsub : ∀ r ∈ (Specification.raw p request (analysisAt answer.entries.val) inst
          parameter e.place x).reads, r ∈ reads := by
        rcases hrest with ⟨-, -, hr⟩ | ⟨v, k, -, -, -, -, hr⟩
        · rw [hr]; exact fun _ h => h
        · rw [hr]; exact fun _ h => List.mem_append_left _ h
      -- what the parameter is before its predicates
      have hraw : ∃ o f, WrittenOut p request answer.frames.val (Specification.raw p request
            (analysisAt answer.entries.val) inst parameter e.place x).reading.outcome o ∧
          Meaning.Gives P σ i x.val q f o ∧
          ∀ m : Usize, WrittenOut p request answer.frames.val (.veto (refusal e.place
            (Specification.raw p request (analysisAt answer.entries.val) inst parameter e.place
              x).provided m)) (.veto (f m.val)) := by
        unfold Specification.raw at hsub ⊢
        rcases written_argument h hwi hframe x with ⟨harg, hnarg⟩ |
          ⟨place, Φa, ta, harg, hsarg, hΦa, hwa⟩
        · simp only [harg, hgivenPart] at hsub ⊢
          cases hg : givenIn request inst.part x with
          | some g =>
            rw [hg] at hgiven
            simp only [hg] at hsub ⊢
            cases hs : σ (i.path ++ [.label q.label]) with
            | none => rw [hs] at hgiven; exact absurd hgiven id
            | some v =>
              rw [hs] at hgiven
              obtain ⟨j, e', hjlt, he', hp⟩ := demanded_entry h.isAnswer he hreads
                (q := ⟨e.place.frame, parameter.given⟩) (hsub _ (by simp))
              obtain ⟨reads', hreads', hgr⟩ := given_means h (List.mem_of_getElem? he') hdn hx hp
              obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
              rw [hframe] at hf'
              obtain rfl := Option.some.inj hf'
              rw [hdef] at hdef'
              obtain rfl := Option.some.inj hdef'
              rw [hx] at hx'
              obtain rfl := Option.some.inj hx'
              rw [hgivenPart, hg] at hrule
              have hdata : ∀ m : Usize, WrittenOut p request answer.frames.val
                  (.veto (refusal e.place true m))
                  (.veto (Meaning.ofData (i.path ++ [.label q.label]) m.val)) := fun m => by
                simp only [refusal, ite_true, Meaning.ofData]
                exact .invalidData ((hkey _).mpr rfl)
              have hnotrows : (∀ ns, g ≠ .Rows ns) →
                  ∃ o f, WrittenOut p request answer.frames.val
                    (analysisAt answer.entries.val ⟨e.place.frame, parameter.given⟩).outcome o ∧
                  Meaning.Gives P σ i x.val q f o ∧
                  ∀ m : Usize, WrittenOut p request answer.frames.val
                    (.veto (refusal e.place true m)) (.veto (f m.val)) := by
                intro hnr
                have hrule' : match measureOf parameter.declared with
                    | some m => GivenMeasure p answer.frames.val (analysisAt answer.entries.val)
                        ⟨e.place.frame, parameter.given⟩ (offsetOf request.instant) m.family
                        parameter.owner g
                        (analysisAt answer.entries.val ⟨e.place.frame, parameter.given⟩) reads'
                    | none => (analysisAt answer.entries.val ⟨e.place.frame, parameter.given⟩) =
                        constant (givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g) ∧
                        reads' = [] := by
                  cases g with
                  | Rows ns => exact absurd rfl (hnr ns)
                  | Item _ => exact hrule
                  | List _ => exact hrule
                have hqm := hw.measure
                cases hmo : measureOf parameter.declared with
                | none =>
                  rw [hmo] at hrule' hqm hgiven
                  simp only at hrule'
                  have hqn : q.measure = none := by
                    cases hqn : q.measure with
                    | none => rfl
                    | some _ => rw [hqn] at hqm; exact absurd hqm id
                  obtain ⟨o, ho, hwo⟩ := given_out_means (p := p) (request := request)
                    (frames := answer.frames.val) (w := none) (scale := fun _ => 0)
                    (reader := ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩)
                    hoffset hvalid (fun _ => .measure) (fun _ => rfl) hgiven hnr
                  refine ⟨o, _, ?_, .request hnarg hs hqn (no_units (by simp) hgiven) ho, hdata⟩
                  rw [hrule'.1]
                  exact hwo
                | some m =>
                  rw [hmo] at hrule' hqm hgiven
                  simp only at hrule'
                  cases hqs : q.measure with
                  | none => rw [hqs] at hqm; exact absurd hqm id
                  | some Fω =>
                    obtain ⟨F, ω⟩ := Fω
                    rw [hqs] at hqm
                    obtain ⟨rfl, howner'⟩ := hqm
                    unfold GivenMeasure at hrule'
                    cases hown : parameter.owner with
                    | none =>
                      rw [hown] at hrule' howner'
                      cases ω with
                      | some _ => exact absurd howner' id
                      | none =>
                        simp only at hrule'
                        obtain ⟨o, ho, hwo⟩ := given_out_means (p := p) (request := request)
                          (frames := answer.frames.val) (w := none)
                          (scale := P.scale m.family.val [] [])
                          (reader := ⟨m.family, none, scaleOf p m.family [] [],
                            offsetOf request.instant⟩)
                          hoffset hvalid (fun _ => .measure)
                          (fun u => scale_means (request := request) hP
                            (frames := answer.frames.val) m.family [] .nil u) hgiven hnr
                        refine ⟨o, _, ?_, .measures hnarg hs hqs .nobody (.literals ho), hdata⟩
                        rw [hrule'.1]
                        exact hwo
                    | some a =>
                      rw [hown] at hrule' howner'
                      cases ω with
                      | none => exact absurd howner' id
                      | some t =>
                        simp only at hrule' howner'
                        obtain ⟨-, -, htyped⟩ := premises_definition h.premises hdn
                        have hpt' := htyped.1 parameter (List.mem_of_getElem? hx)
                        obtain ⟨-, -, hmeas, -⟩ := hpt'
                        obtain ⟨hby, hnby⟩ := hmeas m hmo
                        have hspells : ∃ path, OwnerSpells p a path := by
                          by_cases hb : IsBy m.owned
                          · obtain ⟨path, hpath⟩ := hb
                            obtain ⟨e2, he2, -, hsp2⟩ := hby path hpath
                            rw [hown] at he2
                            obtain rfl := Option.some.inj he2
                            exact ⟨path, hsp2⟩
                          · have := hnby hb
                            rw [hown] at this
                            cases this
                        obtain ⟨path, hspells⟩ := hspells
                        have hje := List.mem_of_getElem? he'
                        have hjle := Nat.le_of_lt hjlt
                        have hq' : ((⟨e.place.frame, a⟩ : Place), true) ∈ reads' := by
                          split at hrule'
                          · rw [hrule'.2]; simp
                          · obtain ⟨_, -, hh⟩ := hrule'
                            have := congrArg Prod.snd hh
                            simp only [headed] at this
                            rw [this]
                            exact List.mem_cons_self
                        rcases howner j e' reads' hjle he' hreads' e.place.frame _ hfi a t hq'
                          (by rw [hcount]; exact howner') path hspells with
                          ⟨w, i', hsome, hwi', hev⟩ | ⟨hnone, rr, hwo, hev⟩
                        · rw [hsome] at hrule'
                          simp only at hrule'
                          obtain ⟨d', hod, hh⟩ := hrule'
                          have ha := congrArg Prod.fst hh
                          have hr := congrArg Prod.snd hh
                          simp only [headed] at ha hr
                          obtain ⟨o, ho, hsc⟩ := hscaled j e' reads' hjle he' hreads' m.family
                            (givenUnits g) w i' d' hwi' hod
                            (fun scale => givenOut ⟨m.family, some w, scale,
                              offsetOf request.instant⟩ g)
                            (fun scale => Meaning.givenOut σ.instant.offset m.family.val (some i')
                              scale v)
                            (by rw [hr]; exact fun y hy => List.mem_cons_of_mem _ hy)
                            (fun s s' hss => given_out_means (p := p) (request := request)
                              (frames := answer.frames.val)
                              (reader := ⟨m.family, some w, s, offsetOf request.instant⟩)
                              hoffset hvalid (fun _ => .owned hwi') hss hgiven hnr)
                          rw [units_means hgiven] at hsc
                          refine ⟨o, _, ?_, .measures hnarg hs hqs (.somebody hev) hsc, hdata⟩
                          rw [ha, Provenance.dependent_outcome]
                          exact ho
                        · rw [hnone] at hrule'
                          simp only at hrule'
                          refine ⟨_, _, ?_, .noMeasures hnarg hs hqs (.unknown hev), hdata⟩
                          rw [hrule'.1]
                          exact hwo
              cases hgiven with
              | item _ => exact hnotrows fun ns => by simp
              | list _ => exact hnotrows fun ns => by simp
              | @rows ns =>
                obtain ⟨-, d', is, hrd, ⟨hisl, hisi⟩, hval⟩ := hrule
                have hqr : q.rows = some d'.val := by
                  rw [← hw.rows, hrd]
                  rfl
                have hqn : q.measure = none := by
                  have hmn : measureOf parameter.declared = none := by
                    unfold rowDefinition at hrd
                    unfold measureOf
                    split at hrd
                    · next hb => rw [hb]
                    · next hb => rw [hb]
                    · cases hrd
                  have hqm := hw.measure
                  rw [hmn] at hqm
                  cases hqn : q.measure with
                  | none => rfl
                  | some _ => rw [hqn] at hqm; exact absurd hqm id
                refine ⟨_, _, ?_, .rows hnarg hs hqr hqn, hdata⟩
                rw [hval]
                refine .value (.list (by simp [Meaning.Instance.rows, hisl]) fun n x' ℓ hx' hℓ => ?_)
                rw [List.getElem?_map] at hx'
                obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hx'
                unfold Meaning.Instance.rows at hℓ
                rw [List.getElem?_map] at hℓ
                obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp hℓ
                obtain ⟨hnl, hnn⟩ := List.getElem?_eq_some_iff.mp hn'
                rw [List.getElem_range] at hnn
                subst hnn
                have hnl' : n < ns.val.length := by simpa using hnl
                obtain ⟨u, rfl⟩ := exists_index ns hnl'
                have hmade := hisi u w _ hw' (List.getElem?_eq_getElem hnl')
                rw [← hw.label]
                exact .ready (.instance' (.row (place := ⟨e.place.frame, parameter.given⟩) (x := x.val)
                  hframe hdef hx rfl hmade hfi))
          | none =>
            rw [hg] at hgiven
            simp only [hg] at hsub ⊢
            have hs : σ (i.path ++ [.label q.label]) = none := by
              cases hs : σ (i.path ++ [.label q.label]) with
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
                obtain ⟨o, ho, hev⟩ := hanywhere e.place.frame i.frame hfi a t (hsub _ (by simp))
                  (by rw [hcount]; exact hdefault)
                exact ⟨o, _, ho, .default hnarg hs hqd hev, fun m => .computation .program⟩
            | none =>
              rw [hdf] at hdefault
              simp only [hdf] at hsub ⊢
              have hqd : q.default = none := by
                cases hqd : q.default with
                | none => rfl
                | some t => rw [hqd] at hdefault; exact absurd hdefault id
              obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads
                (q := ⟨e.place.frame, parameter.given⟩) (hsub _ (by simp))
              obtain ⟨reads', hreads', hgr⟩ := given_means h (List.mem_of_getElem? he') hdn hx hp
              obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
              rw [hframe] at hf'
              obtain rfl := Option.some.inj hf'
              rw [hdef] at hdef'
              obtain rfl := Option.some.inj hdef'
              rw [hx] at hx'
              obtain rfl := Option.some.inj hx'
              rw [hgivenPart, hg] at hrule
              cases hlist : q.list with
              | true =>
                have hne : parameter.declared.list ≠ none := by
                  have := hw.list
                  rw [hlist] at this
                  exact Option.isSome_iff_ne_none.mp this
                simp only [hne, ite_false] at hrule
                refine ⟨_, _, ?_, .noElements hnarg hs hqd hlist, fun m => .computation .program⟩
                rw [hrule.2]
                exact .value (.list rfl (by simp))
              | false =>
              have heq : parameter.declared.list = none := by
                have := hw.list
                rw [hlist] at this
                simpa using this
              simp only [heq, ite_true] at hrule
              refine ⟨_, _, ?_, .nothing hnarg hs hqd hlist, fun m => .computation .program⟩
              rw [hrule.2, ← hplace]
              have hset : {i.path ++ [Meaning.Segment.label q.label]} =
                  {k | ∃ r ∈ ({e.place} : Set Place),
                    Specification.KeyOf p request answer.frames.val r k} := by
                ext key
                simp [hkey]
              rw [hset]
              exact .missing fun r hr => by
                rw [Set.mem_singleton_iff] at hr
                exact ⟨_, hr ▸ (hkey _).mpr rfl⟩
        · simp only [harg] at hsub ⊢
          obtain ⟨o, ho, hev⟩ := hanywhere place.frame Φa hΦa place.term ta
            (hsub _ (by simp)) hwa
          exact ⟨o, _, ho, .argument hsarg hev, fun m => .computation .program⟩
      obtain ⟨o, f, ho, hgives, href⟩ := hraw
      rcases hrest with ⟨hstop, ha, hr⟩ | ⟨v, k, hv, hne, hpred, ha, hr⟩
      · rw [Means, ha]
        refine ⟨o, ho, .parameter hΦi hPD hq hgives ?_⟩
        cases o with
        | veto r => exact .veto
        | value v =>
          have hnone : parameter.predicates.val = [] := by
            refine hstop.resolve_left fun hno => ?_
            generalize (Specification.raw p request (analysisAt answer.entries.val) inst
              parameter e.place x).reading.outcome = out at ho hno
            cases ho with
            | value _ => exact hno _ rfl
          have hempty : q.predicates = [] := by
            have := hw.predicates.length_eq
            rw [hnone] at this
            exact List.length_eq_zero_iff.mp this.symm
          rw [hempty]
          exact .value .all (.value (vs := []) rfl)
      · rw [hv] at ho
        cases ho with
        | @value _ v' hvw =>
          obtain ⟨fk, caller, hfk, hcaller, hks, hki, -, hkimp, -, w, hkv, hkw⟩ := hpred
          obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hdn
          obtain ⟨-, -, -, hkind, -, -⟩ := hparams x parameter hx
          have hkind' : scopeAt p fk = some (.Predicate dn x) := by
            unfold scopeAt
            rw [hks]
            exact hkind
          have hk : WrittenFrame p request answer.frames.val k (.mk i [.ready v']) := by
            refine .mk hfk hkind' rfl (by rw [hki]; exact hcaller) hkimp
              (by rw [hki]; exact hwi) (by rw [hkv]; rfl) ?_
            intro n b v1 hb hv1
            rw [hkv] at hb
            cases n with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv1
              subst hb hv1
              rw [bound, hkw]
              exact .ready hvw
            | succ n => simp at hb
          have hkd : countAt p answer.frames.val k = d.parameters.val.length :=
            countAt_of (definitionAt_scope hfk hkind' rfl hdn)
          obtain ⟨hplen, hpget⟩ := List.forall₂_iff_get.mp hw.predicates
          obtain ⟨os, o', hwalk, hst, ho'⟩ := strict_means
            (checks_walk (P := P) (σ := σ) (i := i) (f := f) (v := v'))
            (p := p) (request := request) (frames := answer.frames.val)
            (rs := parameter.predicates.val.map fun c => Specification.check
              (refusal e.place (Specification.raw p request (analysisAt answer.entries.val) inst
                parameter e.place x).provided c.message)
              (analysisAt answer.entries.val ⟨k, c.condition⟩))
            (ts := q.predicates) (by simpa using hplen)
            (fun n a c ha' hc hbefore => by
              rw [List.getElem?_map] at ha'
              obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp ha'
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc'
              obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hc
              obtain ⟨hm, hcond⟩ := hpget n hi hi'
              simp only [List.get_eq_getElem] at hm hcond
              have hdem := demanded_read (ps := parameter.predicates.val.map fun c =>
                (⟨k, c.condition⟩ : Place)) (by simp) (i := n)
                (by rw [List.getElem?_map, hc']; rfl) hbefore
              obtain ⟨oc, hoc, hev⟩ := hanywhere k _ hk _ _
                (by rw [hr]; exact List.mem_append_right _ hdem) (by rw [hkd]; exact hcond)
              refine ⟨_, check_means (href _) hoc, oc, hev, ?_⟩
              rw [hm])
            (f := fun _ => .value v) (g := fun _ => some (.value v'))
            (fun _ _ _ _ _ => ⟨_, rfl, .value hvw⟩)
          rw [Means, ha, Provenance.dependent_outcome]
          exact ⟨o', ho', .parameter hΦi hPD hq hgives (.value hwalk hst)⟩
    | primitive hn' hterm hlen hw =>
      rename_i node' es op ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      have hne := h.named hmem
      rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha] at hne
      obtain ⟨os, o, hwalk, hs, ho⟩ := strict_means
        (walks_walk (P := P) (σ := σ))
        (p := p) (request := request) (frames := answer.frames.val)
        (rs := (es.val.map (⟨e.place.frame, ·⟩)).map (analysisAt answer.entries.val))
        (ts := ts.map fun t => (Φ, t)) (by simpa using hlen)
        (fun i b t hb ht hbefore => by
          rw [List.getElem?_map] at hb
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
          have hdem := demanded_read (by simp) hq hbefore
          rw [List.getElem?_map] at hq ht
          obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.mp hq
          obtain ⟨t, ht', rfl⟩ := Option.map_eq_some_iff.mp ht
          exact hread a t (by rw [hr]; exact hdem) (hw i a t ha' ht'))
        (f := applyBases (writtenOperator op))
        (g := fun ws => Meaning.applied precision op ws)
        (fun vs ws hv hfrom hout => apply_means hv (hamounts hfrom) fun hmiss => hne (by
          unfold Specification.primitive
          rw [hout, hmiss]))
      rw [Means, ha]
      exact ⟨o, ho, .primitive hwalk (by rw [hP.precision]; exact hs)⟩
    | junction hn' hterm hlen hw =>
      rename_i node' β es ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      simp only [Typed, hterm] at hty
      rw [Means, ha]
      obtain ⟨os, o, ho, hj, hs⟩ := junction_means (β := β) (p := p) (request := request)
        (frames := answer.frames.val) (P := P) (σ := σ) (α := analysisAt answer.entries.val)
        (ps := es.val.map (⟨e.place.frame, ·⟩)) (ts := ts.map fun t => (Φ, t))
        (by simpa using hlen) (fun i q t hq ht hm => by
          rw [List.getElem?_map] at hq ht
          obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.mp hq
          obtain ⟨t, ht', rfl⟩ := Option.map_eq_some_iff.mp ht
          exact hread a t (by rw [hr]; exact hm) (hw i a t ha' ht')) fun q hq hm => by
          obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hq
          exact hbool a (by rw [hr]; exact hm) (hty.2 a ha')
      exact ⟨o, ho, .junction hj hs⟩
    | choose hn' hterm hdw hlen hc hb =>
      rename_i node' df bs td ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      simp only [Typed, hterm] at hty
      rw [Means, ha]
      obtain ⟨o, ho, hch⟩ := choose_means (p := p) (request := request)
        (frames := answer.frames.val) (P := P) (σ := σ) (Φ := Φ)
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
  intro p rk limits plan request answer P σ h hi ha hP hσ r n hn
  have hA := eval_answer h hi ha
  obtain ⟨frame, dn, d, hii⟩ := instance_is hA (φ := 2#usize) .root
  have hidx : dn = p.root := by
    have := hii.index
    exact (UScalar.eq_of_val_eq this).symm
  subst hidx
  obtain ⟨hlen, hout⟩ := hA.isAnswer.outlets d hii.isOf
  have hrl : r < d.outlets.val.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hn).1
  have ho := List.getElem?_eq_getElem hrl
  obtain ⟨n', hn', hpl⟩ := hout r _ ho
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨e, he, hpe⟩ := Option.map_eq_some_iff.mp hpl
  obtain ⟨D, hDn, hD⟩ := written_definition hP hii.isOf
  obtain ⟨q, hq, -, hw⟩ := written_result hD ho
  obtain ⟨o, hwo, hev⟩ := entry_means hA hP hσ n.val e he _
    (by rw [hpe]; exact instance_frame .root hii) q.body
    (by rw [hpe, countAt_of hii.atFrame]; exact hw)
  rw [Provenance.analysisAt_entry hA.isAnswer.once (List.mem_of_getElem? he)] at hwo
  refine ⟨e, o, he, hwo, ?_⟩
  rw [← hP.root]
  exact .result (Φ := (Meaning.Instance.root _).frame) rfl (by
    unfold Meaning.Program.definitionOf
    exact hDn) hq hev

end Lemma.Proofs
