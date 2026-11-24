import Proofs.Answers
import Proofs.Meaning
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

theorem walks_walk : IsWalk (Meaning.Evaluates P σ Φ) (Meaning.Walks P σ Φ) :=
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
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request frames) vs ws → (strict rs f).outcome = f vs →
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
      obtain ⟨o, ho, hwo⟩ := hf _ ws hws hso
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
      | instance' hi => exact .value (.instance' hi)
    | missing hk => exact .missing hk
    | computation hc => exact .computation hc
    | invalidData hk => exact .invalidData hk
    | user => exact .user

/-- 7.8: the checks of a value. -/
theorem checks_walk {i : Meaning.Instance} {f : Nat → Meaning.Reason} {v : Meaning.Value} :
    IsWalk (fun (c : Meaning.Predicate) o => ∃ o', Meaning.Evaluates P σ (.mk i [v]) c.condition o' ∧
      o = Meaning.check f c.message o') (Meaning.Checks P σ i f v) :=
  ⟨.all, fun ⟨_, h, he⟩ hh => .fails h he.symm hh, fun ⟨_, h, he⟩ hw => .holds h he.symm hw,
    fun ⟨_, h, he⟩ hw => .waits h he.symm hw⟩

open Classical in
/-- 7.5: what `and` or `or` demands. -/
theorem join_means {β : Bool} : ∀ {ps : List Place} {ts : List Meaning.Term},
    ps.length = ts.length →
    (∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means p request frames P σ Φ α q t) →
    (∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) →
    ∃ os, Meaning.Joins P σ Φ β ts os ∧
      (((∃ a ∈ readUntil (Reading.Decides β) (ps.map α), a.Absorbs β) ∧
        .value (.boolean β) ∈ os) ∨
      ((∀ a ∈ readUntil (Reading.Decides β) (ps.map α), ¬ a.Absorbs β) ∧
        List.Forall₂ (fun q o => WrittenOut p request frames (α q).outcome o ∧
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
      have hj' : Meaning.Joins P σ Φ β (t :: ts) (o :: os) := by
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
theorem junction_means {β : Bool} {ps : List Place} {ts : List Meaning.Term}
    (hl : ps.length = ts.length)
    (h : ∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means p request frames P σ Φ α q t)
    (hb : ∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) :
    ∃ o, WrittenOut p request frames (junctionOf α β ps).outcome o ∧
      Meaning.Evaluates P σ Φ (.junction β ts) o := by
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

end Combinators

/-! ## Primitives -/

section Primitives

variable {p : Program} {request : Request} {frames : List Frame}

theorem fits_iff_meaning {q : ℚ} : Fits q ↔ Meaning.Fits q := by
  unfold Specification.Fits Specification.Within Meaning.Fits
  rw [show exactBits = Meaning.bits from rfl]

theorem exact_means {q : ℚ} :
    WrittenOut p request frames (Specification.exact .number q) (Meaning.exact q) := by
  unfold Specification.exact Meaning.exact
  by_cases h : Fits q
  · rw [ite_eq_left h, ite_eq_left (fits_iff_meaning.mp h)]
    exact .value .number
  · rw [ite_eq_right h, ite_eq_right fun h' => h (fits_iff_meaning.mpr h')]
    exact .computation .beyondExact

theorem holds_means {b : Prop} [Decidable b] :
    WrittenOut p request frames (.value (.boolean (decide b))) (Meaning.holds b) := .value .boolean

/-- 8.2: a primitive on written values. -/
theorem apply_means {op : Meaning.Operator} {vs : List Val}
    {ws : List Meaning.Value} (h : List.Forall₂ (WrittenValue p request frames) vs ws)
    (hne : applyBases (writtenOperator op) vs ≠ .veto (.missing ∅)) :
    ∃ o, Meaning.apply op ws = some o ∧
      WrittenOut p request frames (applyBases (writtenOperator op) vs) o := by
  have hbase : ∀ {vs : List Val} {ws : List Meaning.Value},
      List.Forall₂ (WrittenValue p request frames) vs ws →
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

end Primitives

/-! ## Entries -/

section Entries

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}
  {P : Meaning.Program} {σ : Meaning.Request}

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
theorem written_apply {count f n : Nat} {e : Usize} {args : List (Nat × Meaning.Term)}
    (h : WrittenTerm p count e (.apply f n args)) : ∃ node a, p.terms.val[e.val]? = some node ∧
      node.term = .Apply a ∧ a.definition.val = f ∧ a.name.val = n ∧
      List.Forall₂ (fun b x => b.literal = false ∧ b.parameter.val = x.1 ∧
        WrittenTerm p count b.term x.2) a.arguments.val args := by
  cases h with
  | apply hn ht _ hlen h1 h2 =>
    refine ⟨_, _, hn, ht, rfl, rfl, List.forall₂_iff_get.mpr ⟨hlen, fun i hi hi' => ?_⟩⟩
    have ha := List.getElem?_eq_getElem hi
    have hx := List.getElem?_eq_getElem hi'
    exact ⟨(h1 i _ _ ha hx).1, (h1 i _ _ ha hx).2, h2 i _ _ ha hx⟩

@[simp] theorem path_applied {Φ : Meaning.Frame} {f n : Nat} {args : List (Nat × Meaning.Term)} :
    (Meaning.Instance.applied Φ f n args).path = Φ.inst.path ++ [.application n] := by
  cases Φ
  simp [Meaning.Instance.path, Meaning.Frame.inst]

/-- The definition of a frame. -/
theorem definitionAt_eq {frames : List Frame} {φ : Usize} {definition : Definition}
    (h : definitionAt p frames φ = some definition) : ∃ frame scope d, frames[φ.val]? = some frame ∧
      scopeAt p frame = some scope ∧ definitionOf scope = some d ∧
      p.definitions.val[d.val]? = some definition := by
  unfold definitionAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨frame, hf, scope, hs, d, hd, hdef⟩ := h
  exact ⟨frame, scope, d, hf, hs, hd, hdef⟩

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
theorem frame_instance (h : AnswerOf p limits request answer) {φ : Usize} {definition : Definition}
    (hdef : definitionAt p answer.frames.val φ = some definition) : ∃ frame inst d,
      answer.frames.val[φ.val]? = some frame ∧
      answer.frames.val[frame.instance.val]? = some inst ∧ inst.instance = frame.instance ∧
      p.definitions.val[d.val]? = some definition ∧ inst.scope = definition.scope ∧
      inst.part = frame.part ∧ scopeAt p inst = some (.Definition d) ∧
      ∃ scope, scopeAt p frame = some scope ∧ definitionOf scope = some d := by
  obtain ⟨frame, scope, d, hf, hs, hd, hdd⟩ := definitionAt_eq hdef
  obtain ⟨scope', hok⟩ := h.framesOk.each φ.val frame hf
  have hsc := hok.atScope
  rw [hs] at hsc
  obtain rfl := Option.some.inj hsc
  obtain ⟨inst, definition', hi, hii, hd', hscope, hpart, -⟩ := hok.instance' d hd
  rw [hdd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain ⟨⟨hkind, -⟩, -⟩ := premises_definition h.premises hdd
  refine ⟨frame, inst, d, hf, hi, hii, hdd, hscope, hpart, ?_, scope, hs, hd⟩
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
  obtain ⟨inst, definition, hi, -, hd, hscope, -, -⟩ := hok.instance' d rfl
  rw [hown, hf] at hi
  obtain rfl := Option.some.inj hi
  obtain ⟨⟨hkind, -, hvars, -⟩, -⟩ := premises_definition h.premises hd
  refine ⟨hown, ?_, definition, hd, definitionAt_of hf hs hd⟩
  have hcount := hok.bounds.count
  rw [hscope, hvars] at hcount
  exact List.length_eq_zero_iff.mp hcount

/-- How a written instance is in the answer. -/
theorem instance_is (h : AnswerOf p limits request answer) {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i) :
    ∃ frame d definition, InstanceIs p request answer.frames.val φ i frame d definition := by
  induction hi using WrittenInstance.rec
    (motive_2 := fun φ Φ _ => ∃ frame inst d definition,
      answer.frames.val[φ.val]? = some frame ∧
      InstanceIs p request answer.frames.val frame.instance Φ.inst inst d definition)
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
  | @applied φ frame caller place f d Φ n args hf horigin hs hc hpart hdef _ ht ih =>
    obtain ⟨hown, hvars, definition, hd, hda⟩ := own_frame h hf hs
    obtain ⟨caller', inst, dc, definition', hc', hinst⟩ := ih
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    obtain ⟨caller', inst', dc', hc', hi', -, hdc', -, hparts, hsi, scope, hscope, hdo⟩ :=
      frame_instance h hdef
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    rw [hinst.at'] at hi'
    obtain rfl := Option.some.inj hi'
    rw [hinst.scope] at hsi
    obtain rfl : dc = dc' := by simpa using hsi
    have hmade := h.framesOk.tree.made φ.val frame hf
    simp only [Made, hs, IsMade, horigin] at hmade
    obtain ⟨node, a, caller', hn, hterm, hfd, hc', -, hcs, -⟩ := hmade
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    obtain ⟨node', a', hn', hterm', -, hname, -⟩ := written_apply ht
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [hterm] at hterm'
    obtain rfl : a = a' := by simpa using hterm'
    obtain ⟨scope', hsc', -, hsp⟩ := (premises_term h.premises hn).1
    rw [← hcs] at hsc'
    unfold scopeAt at hscope
    rw [hscope] at hsc'
    obtain rfl := Option.some.inj hsc'
    rw [hterm] at hsp
    obtain ⟨⟨-, happ⟩, -⟩ := hsp
    rw [hdo] at happ
    obtain ⟨-, definition'', hd'', happ⟩ := happ
    have hpo := PartOf.child hinst.part hd'' happ hn hterm
    refine ⟨frame, f, definition, hf, hown, hs, rfl, hd, hvars, ?_, hda⟩
    rw [path_applied, hpart, ← hparts, ← hname, ← hfd]
    exact hpo
  | mk hf _ _ _ ih =>
    obtain ⟨inst, d, definition, hinst⟩ := ih
    exact ⟨_, inst, d, definition, hf, hinst⟩
  | ready => trivial
  | boolean => trivial
  | number => trivial
  | instance' => trivial

/-- The path of an instance is that of its frame. -/
theorem instance_path (h : AnswerOf p limits request answer) {φ : Usize} {i j : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i)
    (hj : WrittenInstance p request answer.frames.val φ j) : i.path = j.path := by
  have hroot : ∃ g, answer.frames.val[(2#usize : Usize).val]? = some g ∧ g.origin = .Root := by
    obtain ⟨definition, k, f, g, -, -, -, h4, -, -, -, -, -, h10, -⟩ :=
      h.isAnswer.root.instance'.exists'
    exact ⟨g, h4, h10⟩
  obtain ⟨g, hg, hgo⟩ := hroot
  induction hi using WrittenInstance.rec
    (motive_2 := fun φ Φ _ => ∀ Φ', WrittenFrame p request answer.frames.val φ Φ' →
      Φ.inst.path = Φ'.inst.path)
    (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True) generalizing j with
  | root =>
    generalize hφ : (2#usize : Usize) = φ at hj
    cases hj with
    | root => rfl
    | applied hf horigin =>
      rw [← hφ, hg] at hf
      obtain rfl := Option.some.inj hf
      rw [hgo] at horigin
      cases horigin
  | @applied φ frame caller place f d Φ n args hf horigin hs hc hpart hdef _ ht ih =>
    cases hj with
    | root =>
      rw [hg] at hf
      obtain rfl := Option.some.inj hf
      rw [hgo] at horigin
      cases horigin
    | applied hf' horigin' _ _ _ _ hΦ' ht' =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      rw [horigin] at horigin'
      cases horigin'
      rw [path_applied, path_applied, ih _ hΦ']
      obtain ⟨node, a, hn, hterm, -, hname, -⟩ := written_apply ht
      obtain ⟨node', a', hn', hterm', -, hname', -⟩ := written_apply ht'
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hterm'
      obtain rfl : a = a' := by simpa using hterm'
      rw [← hname, ← hname']
  | mk hf _ _ _ ih =>
    rename_i Φ' hΦ'
    cases hΦ' with
    | mk hf' hi' _ _ =>
      rw [hf] at hf'
      obtain rfl := Option.some.inj hf'
      exact ih hi'
  | ready => trivial
  | boolean => trivial
  | number => trivial
  | instance' => trivial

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
  .mk hii.at' (by rw [hii.own]; exact hi) (by rw [hii.variables']; rfl)
    (by rw [hii.variables']; intro k b v hb; simp at hb)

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
    ∃ place Φ definition t, argumentPlace p frame φ x = some place ∧
      i.argument x.val = some (Φ, t) ∧
      WrittenFrame p request answer.frames.val place.frame Φ ∧
      definitionAt p answer.frames.val place.frame = some definition ∧
      WrittenTerm p definition.parameters.val.length place.term t := by
  cases hi with
  | root =>
    obtain ⟨definition, k, f, g, -, -, -, h4, -, -, -, -, -, h10, -⟩ :=
      h.isAnswer.root.instance'.exists'
    rw [h4] at hf
    obtain rfl := Option.some.inj hf
    left
    exact ⟨by unfold argumentPlace; rw [h10], rfl⟩
  | applied hf' horigin hs hc hpart hdef hΦ ht =>
    rename_i frame' caller place f d Φ n args
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨node, a, hn, hterm, -, -, hargs⟩ := written_apply ht
    have hplace : argumentPlace p frame φ x = (argumentOf a.arguments.val x).map
        (fun b => ⟨if b.literal then φ else place.frame, b.term⟩) := by
      unfold argumentPlace
      rw [horigin]
      simp only [hn, hterm]
    have hfind : ∀ {xs : List Argument} {ys : List (Nat × Meaning.Term)},
        List.Forall₂ (fun b x => b.literal = false ∧ b.parameter.val = x.1 ∧
          WrittenTerm p d.parameters.val.length b.term x.2) xs ys →
        (argumentOf xs x = none ∧ ys.find? (fun b => b.1 = x.val) = none) ∨
        ∃ b y, argumentOf xs x = some b ∧ ys.find? (fun b => b.1 = x.val) = some y ∧
          b.literal = false ∧ WrittenTerm p d.parameters.val.length b.term y.2 := by
      intro xs ys hall
      induction hall with
      | nil => exact .inl ⟨rfl, rfl⟩
      | @cons b y xs ys hby _ ih =>
        obtain ⟨hl, hp, hw⟩ := hby
        unfold argumentOf at ih ⊢
        by_cases hx : b.parameter = x
        · refine .inr ⟨b, y, ?_, ?_, hl, hw⟩
          · simp [hx]
          · simp [← hp, hx]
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
      refine ⟨⟨place.frame, b.term⟩, Φ, d, y.2, ?_, ?_, hΦ, hdef, hw⟩
      · rw [hplace, h1]
        simp [hl]
      · simp only [Meaning.Instance.argument, h2, Option.map_some]

/-- 7.8: the request value of a parameter. -/
theorem given_means (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {φ d : Usize} {definition : Definition} {x : Usize}
    {parameter : Parameter} (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hpl : e.place = ⟨φ, parameter.given⟩) :
    ∃ reads, GivenRule p request answer.frames.val (analysisAt answer.entries.val) ⟨φ, parameter.given⟩ x
        (analysisAt answer.entries.val ⟨φ, parameter.given⟩) reads := by
  obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
  obtain ⟨-, ⟨node, hn, -, hterm⟩, -⟩ := hparams x parameter hx
  obtain ⟨node', frame, hn', -, -, reads, -, hrule⟩ := h.isAnswer.ruled e he
  rw [hpl, hn] at hn'
  obtain rfl := Option.some.inj hn'
  rw [hterm] at hrule
  refine ⟨reads, ?_⟩
  rw [← hpl, Provenance.analysisAt_entry h.isAnswer.once he]
  exact hrule

/-- What a read of a parameter gives does not depend on the variables. -/
theorem parameter_anywhere {Φ Φ' : Meaning.Frame} {x : Nat} {o : Meaning.Outcome}
    (hi : Φ.inst = Φ'.inst) (h : Meaning.Evaluates P σ Φ (.parameter x) o) :
    Meaning.Evaluates P σ Φ' (.parameter x) o := by
  cases h with
  | parameter h1 h2 h3 h4 => rw [hi] at h1 h3 h4; exact .parameter h1 h2 h3 h4

/-- Every entry in a written frame, of a term that is written, has the outcome of that term. -/
theorem entry_means (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) :
    ∀ (i : Nat) (e : Entry), answer.entries.val[i]? = some e →
      ∀ Φ, WrittenFrame p request answer.frames.val e.place.frame Φ →
      ∀ definition, definitionAt p answer.frames.val e.place.frame = some definition →
      ∀ t, WrittenTerm p definition.parameters.val.length e.place.term t →
        Means p request answer.frames.val P σ Φ (analysisAt answer.entries.val) e.place t := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he Φ hΦ d hdef t ht
    have hmem := List.mem_of_getElem? he
    obtain ⟨node, frame, hn, hframe, hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e hmem
    rw [← Provenance.analysisAt_entry h.isAnswer.once hmem] at hrule
    -- the frame, its instance, and their definition
    obtain ⟨frame', inst, dn, hf', hinst, hown, hdn, -, hpart, hsi, scope, hsf, hsd⟩ :=
      frame_instance h hdef
    rw [hframe] at hf'
    obtain rfl := Option.some.inj hf'
    have hwi : WrittenInstance p request answer.frames.val frame.instance Φ.inst := by
      cases hΦ with
      | mk hf hi _ _ =>
        rw [hframe] at hf
        obtain rfl := Option.some.inj hf
        exact hi
    obtain ⟨inst', dn', d', hii⟩ := instance_is h hwi
    have hsame := hii.at'
    rw [hinst] at hsame
    obtain rfl := Option.some.inj hsame
    have hsame := hii.scope
    rw [hsi] at hsame
    obtain rfl : dn = dn' := by simpa using hsame
    have hsame := hii.isOf
    rw [hdn] at hsame
    obtain rfl := Option.some.inj hsame
    obtain ⟨D, hDn, hD⟩ := written_definition hP hdn
    have hPD : P.definitionOf Φ.inst = some D := by
      unfold Meaning.Program.definitionOf
      rw [hii.index]
      exact hDn
    have hinstFrame := instance_frame hwi hii
    -- what is read with demand means what it is written for
    have hanywhere : ∀ (f : Usize) Φ' d', WrittenFrame p request answer.frames.val f Φ' →
        definitionAt p answer.frames.val f = some d' →
        ∀ (a : Usize) (t : Meaning.Term), ((⟨f, a⟩ : Place), true) ∈ reads →
        WrittenTerm p d'.parameters.val.length a t →
        Means p request answer.frames.val P σ Φ' (analysisAt answer.entries.val) ⟨f, a⟩ t := by
      intro f Φ' d' hΦ' hd' a t hq hw
      obtain ⟨j, e', hj, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      have := ih j hj e' he' Φ' (by rw [hp]; exact hΦ') d' (by rw [hp]; exact hd') t
        (by rw [hp]; exact hw)
      rwa [hp] at this
    have hread := hanywhere e.place.frame Φ d hΦ hdef
    have hreadInst := hanywhere frame.instance Φ.inst.frame d hinstFrame hii.atFrame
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
      | missing _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | computation _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | invalidData _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | user => exact ⟨_, .value .boolean, .isVeto hev⟩
    | self hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', hf', ha, -⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [Means, ha]
      exact ⟨_, .value (.instance' hwi), .self⟩
    | parameter hn' hterm hl =>
      rename_i node' l
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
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
      obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hdn
      obtain ⟨⟨node', hn', -, hterm'⟩, -⟩ := hparams l _ hx
      obtain ⟨o, ho, hev⟩ := hreadInst _ _ (by rw [hr]; simp) (.own hn' hterm')
      rw [Means, ha]
      exact ⟨o, ho, parameter_anywhere (Φ := Φ.inst.frame) rfl hev⟩
    | result hn' hterm hl =>
      rename_i node' l r
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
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
      obtain ⟨o', ho', hev⟩ := hreadInst _ _ (by rw [hr]; simp) hw
      rw [Means, ha]
      exact ⟨o', ho', .result hPD hq hev⟩
    | binder hn' hterm =>
      rename_i node' k
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', b, hf', hb, hforce⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      cases hΦ with
      | @mk _ frame' i ρ hf _ hlen hvars =>
        rw [hframe] at hf
        obtain rfl := Option.some.inj hf
        have hk := (List.getElem?_eq_some_iff.mp hb).1
        have hv := List.getElem?_eq_getElem (l := ρ) (i := k.val) (by omega)
        cases hvars k.val b _ hb hv with
        | ready hw hwv =>
          rw [hw] at hforce
          simp only [force, Prod.mk.injEq] at hforce
          rw [Means, hforce.1]
          exact ⟨_, .value hwv, .binder hv⟩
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
            have hjr := hanywhere w j.frame definition (instance_frame hwj hij) hda f.2.2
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
              obtain ⟨o', ho', hev'⟩ := hjr _ (by rw [hr]; simp) (by rw [hfx]; exact hwb)
              exact ⟨o', ho', .project hev hPj hfield
                (.result (Φ := j.frame) hPj hq hev')⟩
    | apply hn' hterm hprov hlen h1 h2 =>
      rename_i node' a args
      have hwt : WrittenTerm p d.parameters.val.length e.place.term
          (.apply a.definition.val a.name.val args) := .apply hn' hterm hprov hlen h1 h2
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', w, hf', ha, -, hmade⟩ := hrule
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      obtain ⟨callee, k, fr, gr, hcd, -, -, hgr, -, hgs, -, -, -, hgo, -, hgp, -⟩ := hmade.exists'
      obtain ⟨⟨hkind, -⟩, -⟩ := premises_definition h.premises hcd
      have hgsc : scopeAt p gr = some (.Definition a.definition) := by
        unfold scopeAt
        rw [hgs]
        exact hkind
      rw [Means, ha]
      refine ⟨_, .value (.instance' (.applied hgr hgo hgsc hframe ?_ hdef hΦ hwt)), .apply⟩
      rw [hgp]
      cases frame.part <;> rfl
    | own hn' hterm =>
      rename_i node' x
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨scope', hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      obtain ⟨parameter', hsp, hpt⟩ := hsp
      rw [← hscope] at hsc
      have hsc' : scopeAt p frame = some scope' := hsc
      rw [hsf] at hsc'
      obtain rfl := Option.some.inj hsc'
      have hdef' : scope = .Definition dn := by
        cases scope with
        | Definition d' => simpa [definitionOf] using hsd
        | _ => simp [scopeParameter] at hsp
      subst hdef'
      have hfr : frame.instance = e.place.frame := (own_frame h hframe hsf).1
      have hsame : inst = frame := by
        rw [hfr, hframe] at hinst
        exact (Option.some.inj hinst).symm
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
      rw [hfr] at hwi hreadInst hii
      have hgivenPart : provided request inst x = givenIn request inst.part x := rfl
      have hkey : ∀ key, Specification.KeyOf p request answer.frames.val e.place key ↔
          key = Φ.inst.path ++ [.label q.label] := by
        intro key
        rw [hplace, key_of h hwi hii hx, hw.label]
      have hgiven := hσ _ _ _ _ x parameter hii.part hdn hx
      rw [hw.label] at hgiven
      have hsub : ∀ r ∈ (Specification.raw p request (analysisAt answer.entries.val) inst
          parameter e.place x).reads, r ∈ reads := by
        rcases hrest with ⟨-, -, hr⟩ | ⟨v, k, -, -, -, -, hr⟩
        · rw [hr]; exact fun _ h => h
        · rw [hr]; exact fun _ h => List.mem_append_left _ h
      -- what the parameter is before its predicates
      have hraw : ∃ o f, WrittenOut p request answer.frames.val (Specification.raw p request
            (analysisAt answer.entries.val) inst parameter e.place x).reading.outcome o ∧
          Meaning.Gives P σ Φ.inst x.val q f o ∧
          ∀ m : Usize, WrittenOut p request answer.frames.val (.veto (refusal e.place
            (Specification.raw p request (analysisAt answer.entries.val) inst parameter e.place
              x).provided m)) (.veto (f m.val)) := by
        unfold Specification.raw at hsub ⊢
        rcases written_argument h hwi hframe x with ⟨harg, hnarg⟩ |
          ⟨place, Φa, da, ta, harg, hsarg, hΦa, hda, hwa⟩
        · simp only [harg, hgivenPart] at hsub ⊢
          cases hg : givenIn request inst.part x with
          | some g =>
            rw [hg] at hgiven
            simp only [hg] at hsub ⊢
            cases hs : σ (Φ.inst.path ++ [.label q.label]) with
            | none => rw [hs] at hgiven; exact absurd hgiven id
            | some v =>
              rw [hs] at hgiven
              obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads
                (q := ⟨e.place.frame, parameter.given⟩) (hsub _ (by simp))
              obtain ⟨reads', hgr⟩ := given_means h (List.mem_of_getElem? he') hdn hx hp
              obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
              rw [hframe] at hf'
              obtain rfl := Option.some.inj hf'
              rw [hdef] at hdef'
              obtain rfl := Option.some.inj hdef'
              rw [hx] at hx'
              obtain rfl := Option.some.inj hx'
              rw [hgivenPart, hg] at hrule
              refine ⟨.value v, _, ?_, .request hnarg hs, fun m => ?_⟩
              · cases hgiven with
                | boolean =>
                  simp only [hw.declared.2] at hrule
                  rw [hrule.1]
                  exact .value .boolean
                | number =>
                  simp only [hw.declared.2] at hrule
                  rw [hrule.1]
                  exact .value .number
              · simp only [refusal, ite_true, Meaning.ofData]
                exact .invalidData ((hkey _).mpr rfl)
          | none =>
            rw [hg] at hgiven
            simp only [hg] at hsub ⊢
            have hs : σ (Φ.inst.path ++ [.label q.label]) = none := by
              cases hs : σ (Φ.inst.path ++ [.label q.label]) with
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
                obtain ⟨o, ho, hev⟩ := hreadInst _ _ (hsub _ (by simp)) hdefault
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
              obtain ⟨reads', hgr⟩ := given_means h (List.mem_of_getElem? he') hdn hx hp
              obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
              rw [hframe] at hf'
              obtain rfl := Option.some.inj hf'
              rw [hdef] at hdef'
              obtain rfl := Option.some.inj hdef'
              rw [hx] at hx'
              obtain rfl := Option.some.inj hx'
              rw [hgivenPart, hg] at hrule
              simp only [hw.declared.1, ite_true] at hrule
              refine ⟨_, _, ?_, .nothing hnarg hs hqd, fun m => .computation .program⟩
              rw [hrule.2, ← hplace]
              have hset : {Φ.inst.path ++ [Meaning.Segment.label q.label]} =
                  {k | ∃ r ∈ ({e.place} : Set Place),
                    Specification.KeyOf p request answer.frames.val r k} := by
                ext key
                simp [hkey]
              rw [hset]
              exact .missing fun r hr => by
                rw [Set.mem_singleton_iff] at hr
                exact ⟨_, hr ▸ (hkey _).mpr rfl⟩
        · simp only [harg] at hsub ⊢
          obtain ⟨o, ho, hev⟩ := hanywhere place.frame Φa da hΦa hda place.term ta
            (hsub _ (by simp)) hwa
          exact ⟨o, _, ho, .argument hsarg hev, fun m => .computation .program⟩
      obtain ⟨o, f, ho, hgives, href⟩ := hraw
      rcases hrest with ⟨hstop, ha, hr⟩ | ⟨v, k, hv, hne, hpred, ha, hr⟩
      · rw [Means, ha]
        refine ⟨o, ho, .parameter hPD hq hgives ?_⟩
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
          obtain ⟨fk, caller, hfk, -, hks, hki, -, -, -, w, hkv, hkw⟩ := hpred
          obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hdn
          obtain ⟨-, -, -, hkind, -, -⟩ := hparams x parameter hx
          have hk : WrittenFrame p request answer.frames.val k (.mk Φ.inst [v']) := by
            refine .mk hfk (by rw [hki]; exact hwi) (by rw [hkv]; rfl) ?_
            intro n b v1 hb hv1
            rw [hkv] at hb
            cases n with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv1
              subst hb hv1
              exact .ready (by rw [bound, hkw]) hvw
            | succ n => simp at hb
          have hkd : definitionAt p answer.frames.val k = some d := by
            have hkind' : p.scopes.val[fk.scope.val]? = some (.Predicate dn x) := by
              rw [hks]; exact hkind
            simp [definitionAt, hfk, hkind', definitionOf, hdn]
          obtain ⟨hplen, hpget⟩ := List.forall₂_iff_get.mp hw.predicates
          obtain ⟨os, o', hwalk, hst, ho'⟩ := strict_means
            (checks_walk (P := P) (σ := σ) (i := Φ.inst) (f := f) (v := v'))
            (p := p) (request := request) (frames := answer.frames.val)
            (rs := parameter.predicates.val.map fun c => Specification.check
              (refusal e.place (Specification.raw p request (analysisAt answer.entries.val) inst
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
              obtain ⟨oc, hoc, hev⟩ := hanywhere k _ d hk hkd _ _
                (by rw [hr]; exact List.mem_append_right _ hdem) hcond
              refine ⟨_, check_means (href _) hoc, oc, hev, ?_⟩
              rw [hm])
            (f := fun _ => .value v) (g := fun _ => some (.value v'))
            (fun _ _ _ _ => ⟨_, rfl, .value hvw⟩)
          rw [Means, ha, Provenance.dependent_outcome]
          exact ⟨o', ho', .parameter hPD hq hgives (.value hwalk hst)⟩
    | primitive hn' hterm hlen hw =>
      rename_i node' es op ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      have hne := h.named hmem
      rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha] at hne
      obtain ⟨os, o, hwalk, hs, ho⟩ := strict_means
        (walks_walk (P := P) (σ := σ) (Φ := Φ))
        (p := p) (request := request) (frames := answer.frames.val)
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
    (by rw [hpe]; exact instance_frame .root hii) d (by rw [hpe]; exact hii.atFrame) q.body
    (by rw [hpe]; exact hw)
  rw [Provenance.analysisAt_entry hA.isAnswer.once (List.mem_of_getElem? he)] at hwo
  refine ⟨e, o, he, hwo, ?_⟩
  rw [← hP.root]
  exact .result (Φ := (Meaning.Instance.root _).frame) (by
    unfold Meaning.Program.definitionOf
    exact hDn) hq hev

end Lemma.Proofs
