import Proofs.Theorems
import Proofs.Written
import Specification.Written

/-! The outcomes and the reads of the answers are those of `Specification/Analysis.lean`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

section Combinators

variable {p : Program} {request : Request} {frames : List Frame} {P : Meaning.Program}
  {σ : Meaning.Request} {α : Analyses}

/-! ## Outcomes -/

theorem absorbs_iff {β : Bool} {a : Out} {o : Meaning.Outcome}
    (h : WrittenOut p request frames a o) : a.Absorbs β ↔ o = .value (.boolean β) := by
  unfold Out.Absorbs
  cases h with
  | value hv => cases hv <;> simp
  | _ => simp

theorem written_veto {a : Out} {o : Meaning.Outcome} (h : WrittenOut p request frames a o) :
    a.IsVeto ↔ o.IsVeto := by
  unfold Out.IsVeto Meaning.Outcome.IsVeto
  cases h <;> simp

theorem boolean_means {a : Out} {o : Meaning.Outcome} (h : WrittenOut p request frames a o)
    (hb : ∀ v, a = .value v → ∃ x, v = .boolean x) : o.Boolean := by
  rintro w rfl
  cases h with
  | value hv =>
    obtain ⟨x, rfl⟩ := hb _ rfl
    cases hv
    exact ⟨_, rfl⟩

theorem probe_means {a : Out} {o : Meaning.Outcome} (h : WrittenOut p request frames a o) :
    WrittenOut p request frames (Specification.probe a) (Meaning.probe o) := by
  cases h with
  | value _ => exact .value .boolean
  | veto _ => exact .value .boolean
  | waits hk => exact .waits hk

/-! ## Sites and reads -/

/-- The site that is read at a place has the outcome. -/
structure IsRead (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (α : Analyses) (q : Place) (s : Meaning.Site) (o : Meaning.Outcome) :
    Prop where
  site : WrittenReadSite p request frames q s
  outcome : WrittenOut p request frames (α q) o
  derived : Meaning.Derives P σ s o

/-- A place that is read, as it is written. -/
def ReadIs (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (α : Analyses) (q : Place) (x : Meaning.Read) : Prop :=
  IsRead p request frames P σ α q x.site x.outcome

theorem forall_of_get {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (hl : l.length = l'.length)
    (h : ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → R a b) : List.Forall₂ R l l' :=
  List.forall₂_iff_get.mpr ⟨hl, fun i h1 h2 =>
    h i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)⟩

theorem get_of_forall {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') {i : Nat} {a : A} {b : B} (ha : l[i]? = some a)
    (hb : l'[i]? = some b) : R a b := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact (List.forall₂_iff_get.mp h).2 i h1 h2

theorem forall_append {A B : Type} {R : A → B → Prop} {l m : List A} {l' m' : List B}
    (h : List.Forall₂ R l l') (hm : List.Forall₂ R m m') : List.Forall₂ R (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hab _ ih => exact .cons hab ih

theorem forall_mem {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem forall_mem' {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## Strict operators -/

/-- What a strict operator over places reads. -/
theorem places_walk : IsWalk
    (fun (x : Place × Meaning.Site) o => IsRead p request frames P σ α x.1 x.2 o)
    (fun xs os => ∃ rs, Meaning.Walk Meaning.Outcome.IsVeto (xs.map (·.2)) rs ∧
      Meaning.outcomes rs = os ∧
      List.Forall₂ (ReadIs p request frames P σ α) (strictReads α (xs.map (·.1))) rs) where
  done := ⟨[], .done, rfl, .nil⟩
  stops := by
    rintro ⟨q, s⟩ ts m h
    refine ⟨[⟨s, .veto m⟩], .stop ⟨m, rfl⟩, rfl, ?_⟩
    simp only [List.map_cons, strictReads, walkReads, readUntil]
    rw [ite_eq_left ((written_veto h.outcome).mpr ⟨m, rfl⟩)]
    exact .cons h .nil
  goes := by
    rintro ⟨q, s⟩ ts v os h ⟨rs, h1, rfl, h2⟩
    have hn : ¬ (Meaning.Outcome.value v).IsVeto := by rintro ⟨m, hm⟩; cases hm
    refine ⟨⟨s, .value v⟩ :: rs, .go hn h1, rfl, ?_⟩
    simp only [List.map_cons, strictReads, walkReads, readUntil]
    rw [ite_eq_right fun hv => hn ((written_veto h.outcome).mp hv)]
    exact .cons h h2
  waits := by
    rintro ⟨q, s⟩ ts N os h ⟨rs, h1, rfl, h2⟩
    have hn : ¬ (Meaning.Outcome.waits N).IsVeto := by rintro ⟨m, hm⟩; cases hm
    refine ⟨⟨s, .waits N⟩ :: rs, .go hn h1, rfl, ?_⟩
    simp only [List.map_cons, strictReads, walkReads, readUntil]
    rw [ite_eq_right fun hv => hn ((written_veto h.outcome).mp hv)]
    exact .cons h h2

/-- 7.4, 10.2: a strict operator over places. -/
theorem strictly_means {ps : List Place} {ss : List Meaning.Site} (hl : ps.length = ss.length)
    (h : ∀ (i : Nat) q s, ps[i]? = some q → ss[i]? = some s → q ∈ strictReads α ps →
      ∃ o, IsRead p request frames P σ α q s o)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request frames) vs ws →
      (∀ v ∈ vs, ∃ a ∈ ps.map α, a = .value v) → strict (ps.map α) f = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request frames (f vs) o) :
    ∃ o rs, Meaning.Strictly ss g o rs ∧ WrittenOut p request frames (strict (ps.map α) f) o ∧
      List.Forall₂ (ReadIs p request frames P σ α) (strictReads α ps) rs := by
  obtain ⟨os, o, ⟨rs, h1, rfl, h2⟩, hs, ho⟩ := strict_means (p := p) (request := request)
    (frames := frames) (places_walk (P := P) (σ := σ) (α := α)) (rs := ps.map α)
    (ts := ps.zip ss) (by simp [hl]) (fun i a t ha ht hbefore => by
      rw [List.getElem?_map] at ha
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨hq', hs⟩ := List.getElem?_zip_eq_some.mp ht
      rw [hq] at hq'
      obtain rfl := Option.some.inj hq'
      obtain ⟨o, ho⟩ := h i t.1 t.2 hq hs (strict_read hq hbefore)
      exact ⟨o, ho.outcome, ho⟩) hf
  rw [List.map_snd_zip (by omega)] at h1
  rw [List.map_fst_zip (by omega)] at h2
  exact ⟨o, rs, .mk h1 hs, ho, h2⟩

/-- What the predicates of a value read. -/
theorem checked_walk {k : Usize} {i : Meaning.Instance} {v : Meaning.Value}
    {refused : Predicate → Out} {f : Nat → Meaning.Outcome} : IsWalk
    (fun (x : Predicate × Meaning.Predicate) o => ∃ o',
      IsRead p request frames P σ α ⟨k, x.1.condition⟩ (.term (.mk i [.ready v]) x.2.condition) o' ∧
      WrittenOut p request frames (Specification.check (refused x.1) (α ⟨k, x.1.condition⟩)) o ∧
      Meaning.check f x.2.message o' = o)
    (fun xs os => ∃ rs, Meaning.Checked i f v (xs.map (·.2)) os rs ∧
      List.Forall₂ (ReadIs p request frames P σ α)
        ((readUntil (fun c => (Specification.check (refused c) (α ⟨k, c.condition⟩)).IsVeto)
          (xs.map (·.1))).map fun c => ⟨k, c.condition⟩) rs) where
  done := ⟨[], .done, .nil⟩
  stops := by
    rintro ⟨c, c'⟩ ts m ⟨o', h, hw, hc⟩
    have h1 := Meaning.Checked.stop (i := i) (v := v) (cs := ts.map (·.2)) (c := c') ⟨m, hc⟩
    rw [hc] at h1
    refine ⟨_, h1, ?_⟩
    simp only [List.map_cons, readUntil]
    rw [ite_eq_left ((written_veto hw).mpr ⟨m, rfl⟩)]
    exact .cons h .nil
  goes := by
    rintro ⟨c, c'⟩ ts v' os ⟨o', h, hw, hc⟩ ⟨rs, h1, h2⟩
    have hn : ¬ (Meaning.Outcome.value v').IsVeto := by rintro ⟨m, hm⟩; cases hm
    have h1 := Meaning.Checked.go (c := c') (hc ▸ hn) h1
    rw [hc] at h1
    refine ⟨_, h1, ?_⟩
    simp only [List.map_cons, readUntil]
    rw [ite_eq_right fun hv => hn ((written_veto hw).mp hv)]
    exact .cons h h2
  waits := by
    rintro ⟨c, c'⟩ ts N os ⟨o', h, hw, hc⟩ ⟨rs, h1, h2⟩
    have hn : ¬ (Meaning.Outcome.waits N).IsVeto := by rintro ⟨m, hm⟩; cases hm
    have h1 := Meaning.Checked.go (c := c') (hc ▸ hn) h1
    rw [hc] at h1
    refine ⟨_, h1, ?_⟩
    simp only [List.map_cons, readUntil]
    rw [ite_eq_right fun hv => hn ((written_veto hw).mp hv)]
    exact .cons h h2

/-! ## Junctions -/

theorem written_split {A B : Type} {R : A → B → Prop} : ∀ {l m : List A} {bs : List B},
    List.Forall₂ R (l ++ m) bs → ∃ l' m', List.Forall₂ R l l' ∧ List.Forall₂ R m m' ∧ bs = l' ++ m'
  | [], _, bs, h => ⟨[], bs, .nil, h, rfl⟩
  | _ :: _, _, _, .cons h hs => by
    obtain ⟨l', m', h1, h2, rfl⟩ := written_split hs
    exact ⟨_ :: l', m', .cons h h1, h2, rfl⟩

/-- 7.5: what `and` or `or` gives, of written outcomes. -/
theorem joined_written {β : Bool} {xs : List Out} {os : List Meaning.Outcome}
    (h : List.Forall₂ (WrittenOut p request frames) xs os) (hb : ∀ o ∈ os, o.Boolean) :
    ∃ o, Meaning.Junction β os o ∧ WrittenOut p request frames (junction β xs) o := by
  have habs : (∀ a ∈ xs, ¬ a.Absorbs β) → .value (.boolean β) ∉ os := by
    intro hn hm
    obtain ⟨a, ha, hab⟩ := forall_mem h _ hm
    exact hn a ha ((absorbs_iff hab).mpr rfl)
  rcases junction_cases β xs with ⟨pre, post, rfl, -, hj⟩ | ⟨hn, ⟨a, ha, N, rfl⟩, hj⟩ |
    ⟨hn, hw, pre, m, post, rfl, hp, hj⟩ | ⟨hn, ⟨vs, rfl⟩, hj⟩
  · obtain ⟨o, ho, hao⟩ := forall_mem' h (.value (.boolean β)) (by simp)
    rw [(absorbs_iff (β := β) hao).mp rfl] at ho
    exact ⟨_, .absorbed ho, by rw [hj]; exact .value .boolean⟩
  · obtain ⟨o, ho, hao⟩ := forall_mem' h _ ha
    cases hao
    exact ⟨_, .waits (habs hn) ⟨_, ho⟩, by rw [hj]; exact written_waited h⟩
  · have hnw : ∀ N, .waits N ∉ os := by
      intro N hm
      obtain ⟨a, ha, hab⟩ := forall_mem h _ hm
      cases hab
      exact hw _ ha ⟨_, rfl⟩
    have hna := habs hn
    obtain ⟨before, rest, h1, h2, rfl⟩ := written_split h
    cases h2 with
    | cons hm _ =>
      cases hm with
      | veto hc =>
        refine ⟨_, .veto hna hnw rfl fun o ho => ?_, by rw [hj]; exact .veto hc⟩
        obtain ⟨a, ha, hab⟩ := forall_mem h1 o ho
        cases hab with
        | value _ => exact ⟨_, rfl⟩
        | veto _ => exact absurd ⟨_, rfl⟩ (hp _ ha)
        | waits _ => exact absurd ⟨_, rfl⟩ (hw _ (List.mem_append_left _ ha))
  · refine ⟨_, .all fun o ho => ?_, by rw [hj]; exact .value .boolean⟩
    obtain ⟨a, ha, hab⟩ := forall_mem h o ho
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    cases hab with
    | value _ =>
      obtain ⟨x, rfl⟩ := hb _ ho _ rfl
      have hx : x ≠ β := by
        rintro rfl
        exact habs hn ho
      cases x <;> cases β <;> simp_all

/-- What `and` or `or` over places reads. -/
theorem joined_walk {β : Bool} : ∀ {ps : List Place} {ss : List Meaning.Site},
    ps.length = ss.length →
    (∀ (i : Nat) q s, ps[i]? = some q → ss[i]? = some s → q ∈ junctionReads α β ps →
      ∃ o, IsRead p request frames P σ α q s o) →
    ∃ rs, Meaning.Walk (· = .value (.boolean β)) ss rs ∧
      List.Forall₂ (ReadIs p request frames P σ α) (junctionReads α β ps) rs
  | [], [], _, _ => ⟨[], .done, .nil⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | q :: ps, s :: ss, hl, h => by
    by_cases ha : (α q).Absorbs β
    · have hr : junctionReads α β (q :: ps) = [q] := by
        simp only [junctionReads, walkReads, readUntil]
        rw [ite_eq_left ha]
      rw [hr] at h ⊢
      obtain ⟨o, ho⟩ := h 0 q s rfl rfl (by simp)
      exact ⟨_, .stop ((absorbs_iff ho.outcome).mp ha), .cons ho .nil⟩
    · have hr : junctionReads α β (q :: ps) = q :: junctionReads α β ps := by
        simp only [junctionReads, walkReads, readUntil]
        rw [ite_eq_right ha]
      rw [hr] at h ⊢
      obtain ⟨o, ho⟩ := h 0 q s rfl rfl (by simp)
      obtain ⟨rs, h1, h2⟩ := joined_walk (ps := ps) (ss := ss) (by simpa using hl)
        fun i q' s' hq hs hm => h (i + 1) q' s' (by simpa using hq) (by simpa using hs)
          (List.mem_cons_of_mem _ hm)
      exact ⟨_, .go (fun hn => ha ((absorbs_iff ho.outcome).mpr hn)) h1, .cons ho h2⟩

/-- 7.5, 10.2: `and` and `or` over places. -/
theorem joined_means {β : Bool} {ps : List Place} {ss : List Meaning.Site}
    (hl : ps.length = ss.length)
    (h : ∀ (i : Nat) q s, ps[i]? = some q → ss[i]? = some s → q ∈ junctionReads α β ps →
      ∃ o, IsRead p request frames P σ α q s o)
    (hb : ∀ q ∈ ps, q ∈ junctionReads α β ps → ∀ v, α q = .value v → ∃ b, v = .boolean b) :
    ∃ o rs, Meaning.Joined β ss o rs ∧
      WrittenOut p request frames (Specification.junctionOf α β ps) o ∧
      List.Forall₂ (ReadIs p request frames P σ α) (junctionReads α β ps) rs := by
  obtain ⟨rs, h1, h2⟩ := joined_walk hl h
  have hbool : ∀ r ∈ rs, r.outcome.Boolean := by
    intro x hx
    obtain ⟨q, hq, hread⟩ := forall_mem h2 x hx
    exact boolean_means hread.outcome (hb q (mem_readUntil hq) hq)
  obtain ⟨o, ho, hw⟩ := joined_written (β := β) (xs := (junctionReads α β ps).map α)
    (os := Meaning.outcomes rs)
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (h2.imp fun _ _ h => h.outcome)))
    (by
      intro o ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      exact hbool x hx)
  refine ⟨o, rs, .mk h1 hbool ho, ?_, h2⟩
  unfold junctionReads walkReads at hw
  rw [← readUntil_map, junction_readUntil] at hw
  exact hw

/-! ## Choices -/

/-- 7.6, 10.2: a choice, its branches from last to first. -/
theorem chosen_means {reads : List Place} {d : Option Place}
    {last : Meaning.Outcome → List Meaning.Read → Prop}
    (hlast : d.toList ⊆ reads → ∃ o rs, last o rs ∧ WrittenOut p request frames (ending α d) o ∧
      List.Forall₂ (ReadIs p request frames P σ α) d.toList rs) :
    ∀ {cs : List (Place × Place)} {ss : List (Meaning.Site × Meaning.Site)},
    cs.length = ss.length → chooseReads α cs d ⊆ reads →
    (∀ (i : Nat) c s, cs[i]? = some c → ss[i]? = some s →
      (c.1 ∈ reads → (∃ o, IsRead p request frames P σ α c.1 s.1 o) ∧
        ∀ v, α c.1 = .value v → ∃ b, v = .boolean b) ∧
      (c.2 ∈ reads → ∃ o, IsRead p request frames P σ α c.2 s.2 o)) →
    ∃ o rs, Meaning.Chosen last ss o rs ∧
      WrittenOut p request frames (Specification.choose α cs d) o ∧
      List.Forall₂ (ReadIs p request frames P σ α) (chooseReads α cs d) rs
  | [], [], _, hsub, _ => by
    obtain ⟨o, rs, h1, h2, h3⟩ := hlast hsub
    exact ⟨o, rs, .last h1, h2, h3⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (c, b) :: cs, (sc, sb) :: ss, hl, hsub, h => by
    obtain ⟨hc, hbr⟩ := h 0 (c, b) (sc, sb) rfl rfl
    obtain ⟨⟨o, ho⟩, hbool⟩ := hc (hsub (by simp [chooseReads]))
    simp only [Specification.choose]
    by_cases hn : (α c).NoValue
    · have hr : chooseReads α ((c, b) :: cs) d = [c] := by
        cases hco : α c with
        | value v => exact absurd hco (hn v)
        | _ => simp [chooseReads, hco]
      rw [branch_stop hn, hr]
      exact ⟨o, _, .stops (written_noValue ho.outcome hn), ho.outcome, .cons ho .nil⟩
    · obtain ⟨v, hco⟩ : ∃ v, α c = .value v := by simpa [Out.NoValue] using hn
      obtain ⟨x, rfl⟩ := hbool v hco
      obtain rfl : o = .value (.boolean x) := (absorbs_iff ho.outcome).mp hco
      rw [hco]
      cases x with
      | true =>
        have hr : chooseReads α ((c, b) :: cs) d = [c, b] := by simp [chooseReads, hco]
        obtain ⟨o', ho'⟩ := hbr (hsub (by rw [hr]; simp))
        rw [hr]
        exact ⟨o', _, .yes, ho'.outcome, .cons ho (.cons ho' .nil)⟩
      | false =>
        have hr : chooseReads α ((c, b) :: cs) d = c :: chooseReads α cs d := by
          simp [chooseReads, hco]
        rw [hr] at hsub ⊢
        obtain ⟨o', rs, h1, h2, h3⟩ := chosen_means hlast (cs := cs) (ss := ss)
          (by simpa using hl) (fun r hr => hsub (List.mem_cons_of_mem _ hr))
          fun i c s hc hs => h (i + 1) c s (by simpa using hc) (by simpa using hs)
        exact ⟨o', _, .no h1, by rw [branch_false (by simp)]; exact h2, .cons ho h3⟩

end Combinators

/-! ## Entries -/

section Entries

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}
  {P : Meaning.Program} {σ : Meaning.Request}

/-- A frame of a definition as it is written, with its instance and the definition. -/
theorem frame_is (h : AnswerOf p limits request answer) (hP : WrittenProgram p P) {φ : Usize}
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val φ Φ) {frame : Frame}
    (hframe : answer.frames.val[φ.val]? = some frame) {scope : Scope} {dn : Usize}
    (hs : scopeAt p frame = some scope) (hd : definitionOf scope = some dn) :
    ∃ i inst d D, Φ.inst = some i ∧
      WrittenInstance p request answer.frames.val frame.instance i ∧
      InstanceIs p request answer.frames.val frame.instance i inst dn d ∧
      countAt p answer.frames.val φ = d.parameters.val.length ∧
      countAt p answer.frames.val frame.instance = d.parameters.val.length ∧
      definitionAt p answer.frames.val φ = some d ∧
      P.definitionOf i = some D ∧ WrittenDefinition p d D ∧
      WrittenFrame p request answer.frames.val frame.instance i.frame := by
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

/-- The own term of a parameter: the frame is the instance frame, and the parameter is that of the
definition. -/
theorem own_is (h : AnswerOf p limits request answer) {φ : Usize} {frame : Frame} {e : Usize}
    {node : Node} (hframe : answer.frames.val[φ.val]? = some frame)
    (hn : p.terms.val[e.val]? = some node) (hscope : frame.scope = node.scope) {x : Usize}
    (hterm : node.term = .Parameter x) : frame.instance = φ ∧ ∃ d definition parameter,
      scopeAt p frame = some (.Definition d) ∧ p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ parameter.term = e := by
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
  rw [hterm] at hsp
  obtain ⟨parameter, hsp, hpt⟩ := hsp
  rw [← hscope] at hsc
  have hsf : scopeAt p frame = some scope := hsc
  obtain ⟨d, rfl⟩ : ∃ d, scope = .Definition d := by
    cases scope with
    | Definition d' => exact ⟨d', rfl⟩
    | _ => simp [scopeParameter] at hsp
  obtain ⟨hown, -, definition, hd, -⟩ := own_frame h hframe hsf
  refine ⟨hown, d, definition, parameter, hsf, hd, ?_, hpt⟩
  simpa only [scopeParameter, hd, Option.bind_eq_bind, Option.bind_some] using hsp

/-- An entry with what it reads, all of which is as it is written. -/
structure Here (p : Program) (limits : Limits) (request : Request) (answer : Answer)
    (P : Meaning.Program) (σ : Meaning.Request) (e : Entry) (reads : List Place)
    (node : Node) (frame : Frame) : Prop where
  isAnswer : AnswerOf p limits request answer
  program : WrittenProgram p P
  data : WrittenRequest p request σ
  mem : e ∈ answer.entries.val
  atTerm : p.terms.val[e.place.term.val]? = some node
  atFrame : answer.frames.val[e.place.frame.val]? = some frame
  scope : frame.scope = node.scope
  rule : Specification.Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
    (analysisAt answer.entries.val e.place) reads node.term
  entry : ∀ q, q ∈ reads → ∃ e' ∈ answer.entries.val, e'.place = q
  good : ∀ q s, q ∈ reads → WrittenSite p request answer.frames.val q s →
    ∃ b, WrittenOut p request answer.frames.val (analysisAt answer.entries.val q) b ∧
      Meaning.Derives P σ s b

/-- A site has a rule, with what is written. -/
def Found (p : Program) (request : Request) (answer : Answer) (P : Meaning.Program)
    (σ : Meaning.Request) (e : Entry) (reads : List Place) (s : Meaning.Site) : Prop :=
  ∃ a rs, Meaning.Rule P σ s a rs ∧ WrittenOut p request answer.frames.val
      (analysisAt answer.entries.val e.place) a ∧
    List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) reads rs

variable {e : Entry} {reads : List Place} {node : Node} {frame : Frame}

/-- A term that is read in a frame, at a place that has an entry. -/
theorem read_term (h : AnswerOf p limits request answer) (hP : WrittenProgram p P) {f a : Usize}
    {Φ : Meaning.Frame} {t : Meaning.Term}
    (hentry : ∃ e' ∈ answer.entries.val, e'.place = ⟨f, a⟩)
    (hgood : ∀ s, WrittenSite p request answer.frames.val ⟨f, a⟩ s →
      ∃ b, WrittenOut p request answer.frames.val (analysisAt answer.entries.val ⟨f, a⟩) b ∧
        Meaning.Derives P σ s b)
    (hΦ : WrittenFrame p request answer.frames.val f Φ)
    (ht : WrittenTerm p (countAt p answer.frames.val f) a t) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨f, a⟩
      (.term Φ t) b := by
  obtain ⟨e', he', hp⟩ := hentry
  obtain ⟨n, g, hn, hg, hs, -⟩ := h.isAnswer.ruled e' he'
  rw [hp] at hn hg
  by_cases hown : ∃ x, n.term = .Parameter x
  · obtain ⟨x, hx⟩ := hown
    obtain ⟨hgi, dn, definition, parameter, hsg, hd, hxp, hpt⟩ := own_is h hg hn hs hx
    obtain ⟨i, inst, d', D, hΦi, hwi, hii, -, -, hda, -⟩ := frame_is h hP hΦ hg hsg rfl
    have hsame := hii.isOf
    rw [hd] at hsame
    obtain rfl := Option.some.inj hsame
    rw [hgi] at hwi
    have hsite : WrittenSite p request answer.frames.val ⟨f, a⟩ (.parameter i x.val) :=
      .parameter hwi hda hxp hpt.symm
    obtain ⟨b, hb, hder⟩ := hgood _ hsite
    have htx : t = .parameter x.val := by
      cases ht <;> simp_all
    subst htx
    refine ⟨b, .inr ⟨Φ, i, x.val, rfl, hΦi, hsite⟩, hb, .mk (.read hΦi) ?_⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact hder
  · have hsite : WrittenSite p request answer.frames.val ⟨f, a⟩ (.term Φ t) :=
      .term hn (fun x hx => hown ⟨x, hx⟩) hΦ ht
    obtain ⟨b, hb, hder⟩ := hgood _ hsite
    exact ⟨b, .inl hsite, hb, hder⟩

theorem Here.term (H : Here p limits request answer P σ e reads node frame) {f a : Usize}
    {Φ : Meaning.Frame} {t : Meaning.Term} (hq : (⟨f, a⟩ : Place) ∈ reads)
    (hΦ : WrittenFrame p request answer.frames.val f Φ)
    (ht : WrittenTerm p (countAt p answer.frames.val f) a t) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨f, a⟩
      (.term Φ t) b :=
  read_term H.isAnswer H.program (H.entry _ hq) (fun s hs => H.good _ s hq hs) hΦ ht

theorem Here.site (H : Here p limits request answer P σ e reads node frame) {q : Place}
    {s : Meaning.Site} (hq : q ∈ reads) (hs : WrittenSite p request answer.frames.val q s) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b := by
  obtain ⟨b, hb, hder⟩ := H.good _ _ hq hs
  exact ⟨b, .inl hs, hb, hder⟩

/-- There is no value, or the value that is written. -/
theorem outcome_cases {q : Place} {s : Meaning.Site} {b : Meaning.Outcome}
    (hb : IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b) :
    ((analysisAt answer.entries.val q).NoValue ∧ b.NoValue) ∨
    ∃ v w, analysisAt answer.entries.val q = .value v ∧ b = .value w ∧
      WrittenValue p request answer.frames.val v w := by
  have ho := hb.outcome
  by_cases hn : (analysisAt answer.entries.val q).NoValue
  · exact .inl ⟨hn, written_noValue ho hn⟩
  · obtain ⟨v, hv⟩ : ∃ v, analysisAt answer.entries.val q = .value v := by
      simpa [Out.NoValue] using hn
    rw [hv] at ho
    cases ho with
    | value hw => exact .inr ⟨v, _, hv, rfl, hw⟩

/-- What a place of a term of instances is. -/
theorem Here.instance (H : Here p limits request answer P σ e reads node frame) {q : Place}
    (hq : q ∈ reads) {n : Node} (hn : p.terms.val[q.term.val]? = some n)
    {ds : alloc.vec.Vec Usize} (hl : n.ty.list = none) (hf : BaseFits n.ty.base (.Instance ds))
    {s : Meaning.Site} {b : Meaning.Outcome}
    (hb : IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b) :
    (∃ w i, instanceOf (analysisAt answer.entries.val q) = some w ∧
      WrittenInstance p request answer.frames.val w i ∧ b = .value (.instance i)) ∨
    (instanceOf (analysisAt answer.entries.val q) = none ∧ b.NoValue) := by
  obtain ⟨e', he', rfl⟩ := H.entry _ hq
  rcases outcome_cases hb with ⟨h1, h2⟩ | ⟨v, w, h1, h2, h3⟩
  · refine .inr ⟨?_, h2⟩
    unfold instanceOf
    split
    · next h => exact absurd h (h1 _)
    · rfl
  · obtain ⟨i, rfl⟩ := place_instance H.isAnswer he' hn hl hf h1
    cases h3 with
    | instance' hwi => exact .inl ⟨i, _, by unfold instanceOf; rw [h1], hwi, h2⟩

/-- A strict operator over places that are read. -/
theorem Here.strictly (H : Here p limits request answer P σ e reads node frame) {ps : List Place}
    {ss : List Meaning.Site} (hl : ps.length = ss.length)
    (hgood : ∀ (i : Nat) q s, ps[i]? = some q → ss[i]? = some s → q ∈ reads →
      ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b)
    (hsub : strictReads (analysisAt answer.entries.val) ps ⊆ reads)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
      (∀ v ∈ vs, AmountFits v) →
      strict (ps.map (analysisAt answer.entries.val)) f = f vs →
      ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) :
    ∃ a rs, Meaning.Strictly ss g a rs ∧ WrittenOut p request answer.frames.val
        (strict (ps.map (analysisAt answer.entries.val)) f) a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (strictReads (analysisAt answer.entries.val) ps) rs := by
  refine strictly_means hl (fun i q s hq hs hm => hgood i q s hq hs (hsub hm))
    fun vs ws hvw hfrom => hf vs ws hvw fun v hv => ?_
  obtain ⟨a, ha, hav⟩ := hfrom v hv
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
  exact amount_fits H.isAnswer hav

/-- Operands that are read in the frame. -/
theorem Here.operand (H : Here p limits request answer P σ e reads node frame) {Φ : Meaning.Frame}
    (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {es : List Usize}
    {ts : List Meaning.Term}
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) (i : Nat) (q : Place)
    (s : Meaning.Site)
    (hq : (es.map fun a => (⟨e.place.frame, a⟩ : Place))[i]? = some q)
    (hs : (ts.map fun t => Meaning.Site.term Φ t)[i]? = some s) (hm : q ∈ reads) :
    ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) q s b := by
  rw [List.getElem?_map] at hq hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact H.term hm hΦ (hw i a t ha ht)

/-- What depends on the scales of units for an owner. -/
theorem Here.scaled (H : Here p limits request answer P σ e reads node frame) {F : Usize}
    {us : List Usize} {w d : Usize} {i : Meaning.Instance}
    (hwi : WrittenInstance p request answer.frames.val w i) (hod : OwnedBy p answer.frames.val w d)
    {f : (Usize → ℚ) → Out} {g : (Nat → ℚ) → Option Meaning.Outcome}
    (hsub : (Specification.scaled p (analysisAt answer.entries.val) d F us w f).2 ⊆ reads)
    (hfg : ∀ s s', (∀ u : Usize, s u = s' u.val) → ∃ o, g s' = some o ∧
      WrittenOut p request answer.frames.val (f s) o) :
    ∃ a rs, Meaning.Sized P F.val (us.map (·.val)) g (some i) a rs ∧
      WrittenOut p request answer.frames.val
        (Specification.scaled p (analysisAt answer.entries.val) d F us w f).1 a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (Specification.scaled p (analysisAt answer.entries.val) d F us w f).2 rs := by
  have hP := H.program
  obtain ⟨wf, dn', definition', hii⟩ := instance_is H.isAnswer hwi
  obtain ⟨wf', wscope, hwf', hws, hwd⟩ := hod
  rw [hii.at'] at hwf'
  obtain rfl := Option.some.inj hwf'
  have hwscope : scopeAt p wf = some wscope := hws
  rw [hii.scope] at hwscope
  obtain rfl := Option.some.inj hwscope
  obtain rfl : dn' = d := by simpa [definitionOf] using hwd
  have hterms := scale_terms hP hwi hii F (dynamicUnits p F us)
  rw [dynamics_means hP] at hterms
  unfold Specification.scaled at hsub ⊢
  simp only at hsub ⊢
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ss := (P.scaleTerms F.val (P.dynamics F.val (us.map (·.val))) i).map fun x =>
      Meaning.Site.term x.1 x.2)
    (by rw [List.length_map]; exact hterms.length_eq)
    (fun n q s hq hs hm => by
      rw [List.getElem?_map] at hs
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hwfr, hwt⟩ := get_of_forall hterms hq hx
      exact H.term hm hwfr hwt)
    hsub
    (f := fun vs => f (scaleOf p F (dynamicUnits p F us) vs))
    (g := fun ws => g (P.scale F.val (P.dynamics F.val (us.map (·.val))) ws))
    (fun vs ws hvw _ _ => hfg _ _ fun u => by
      rw [scale_means hP F (dynamicUnits p F us) hvw u, dynamics_means hP])
  exact ⟨a, rs, .scales h1, h2, h3⟩

/-- A thunk that is forced. -/
theorem Here.forced (H : Here p limits request answer P σ e reads node frame) {x : Thunk}
    {ℓ : Meaning.Thunk} (hx : WrittenThunk p request answer.frames.val x ℓ)
    (hsub : (force (analysisAt answer.entries.val) x).2 ⊆ reads) :
    ∃ a rs, Meaning.Forced ℓ a rs ∧ WrittenOut p request answer.frames.val
        (force (analysisAt answer.entries.val) x).1 a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (force (analysisAt answer.entries.val) x).2 rs := by
  cases hx with
  | ready hv => exact ⟨_, _, .ready, .value hv, .nil⟩
  | @place pl Φ t hwf hwt =>
    obtain ⟨b, hb⟩ := H.term (f := pl.frame) (a := pl.term) (hsub (by simp [force])) hwf
      hwt
    exact ⟨_, _, .term, hb.outcome, .cons hb .nil⟩

/-- A place of a term of booleans that is read has booleans as its values. -/
theorem Here.boolean (H : Here p limits request answer P σ e reads node frame) {f a : Usize}
    (hq : (⟨f, a⟩ : Place) ∈ reads) (hk : HasKind p a .Boolean) (v : Val)
    (hv : analysisAt answer.entries.val ⟨f, a⟩ = .value v) : ∃ b, v = .boolean b := by
  obtain ⟨e', he', hp⟩ := H.entry _ hq
  refine boolean_value H.isAnswer he' (by rw [hp]; exact hk) ?_
  rw [hp]; exact hv

/-- What the variables of the frame are bound to. -/
theorem Here.variables (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) :
    frame.variables.val.length = Φ.bound.length ∧
      ∀ (k : Nat) b ℓ, frame.variables.val[k]? = some b → Φ.bound[k]? = some ℓ →
        WrittenThunk p request answer.frames.val (bound b) ℓ := by
  have hframe := H.atFrame
  generalize hφ : e.place.frame = φ at hΦ
  cases hΦ with
  | top =>
    obtain ⟨root, hr, -, -, -, hv⟩ := H.isAnswer.isAnswer.root.root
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

theorem Here.named (H : Here p limits request answer P σ e reads node frame) :
    analysisAt answer.entries.val e.place ≠ .waits ∅ := by
  rw [Provenance.analysisAt_entry H.isAnswer.isAnswer.once H.mem]
  exact H.isAnswer.somewhere H.mem

theorem Here.typed (H : Here p limits request answer P σ e reads node frame) : Typed p node :=
  (premises_term H.isAnswer.premises H.atTerm).2.2.2

/-- A site without reads. -/
theorem found_nothing {s : Meaning.Site} {a : Meaning.Outcome} (hr : reads = [])
    (hrule : Meaning.Rule P σ s a [])
    (ha : WrittenOut p request answer.frames.val (analysisAt answer.entries.val e.place) a) :
    Found p request answer P σ e reads s := by
  subst hr
  exact ⟨a, [], hrule, ha, .nil⟩

/-! ## Reads of other places -/

theorem Here.foundRead (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {l : Usize}
    (hterm : node.term = .Read l) (hl : l.val < countAt p answer.frames.val e.place.frame) :
    Found p request answer P σ e reads (.term Φ (.parameter l.val)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  obtain ⟨definition, hsd, -⟩ := hsp
  rw [← H.scope] at hsc hsd
  obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
    unfold scopeDefinition at hsd
    simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
    obtain ⟨dn, hdn, -⟩ := hsd
    exact ⟨dn, hdn⟩
  obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ :=
    frame_is H.isAnswer H.program hΦ hframe hsc hdn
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
  obtain ⟨b, hb⟩ := H.site (q := ⟨frame.instance, (d.parameters.val[l.val]).term⟩)
    (by rw [hr]; simp) (.parameter hwi hii.atFrame hx rfl)
  exact ⟨b, _, .read hΦi, by rw [ha]; exact hb.outcome,
    by rw [hr]; exact .cons hb .nil⟩

theorem Here.foundResult (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {l : Usize}
    {r : Nat} (hterm : node.term = .Read l)
    (hl : l.val = countAt p answer.frames.val e.place.frame + r) :
    Found p request answer P σ e reads (.term Φ (.result r)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  obtain ⟨definition, hsd, -⟩ := hsp
  rw [← H.scope] at hsc hsd
  obtain ⟨dn, hdn⟩ : ∃ dn, definitionOf scope = some dn := by
    unfold scopeDefinition at hsd
    simp only [hsc, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hsd
    obtain ⟨dn, hdn, -⟩ := hsd
    exact ⟨dn, hdn⟩
  obtain ⟨i, inst, d, D, hΦi, hwi, hii, hcount, hcounti, -, hPD, hD, hfi⟩ :=
    frame_is H.isAnswer H.program hΦ hframe hsc hdn
  rw [hcount] at hl
  obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hii.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  unfold fields at hfield
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_map] at hfield
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hfield
  rw [List.length_map, hl, Nat.add_sub_cancel_left] at ho
  obtain ⟨q, hq, -, hw⟩ := written_result hD ho
  obtain ⟨b, hb⟩ := H.term (f := frame.instance) (a := o.body) (by rw [hr]; simp) hfi
    (by rw [hcounti]; exact hw)
  exact ⟨b, _, .result hΦi hPD hq, by rw [ha]; exact hb.outcome,
    by rw [hr]; exact .cons hb .nil⟩

theorem Here.foundImplicit (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {g : Usize}
    (hterm : node.term = .Implicit g) :
    Found p request answer P σ e reads (.term Φ (.implicit g.val)) := by
  have hrule := H.rule
  have hframe := H.atFrame
  rw [hterm] at hrule
  obtain ⟨frame', b, hf', hb, hfollow⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  have hbi := binding_is H.isAnswer H.program hΦ hframe hb
  cases b with
  | Place pl =>
    obtain ⟨ha, hr⟩ := hfollow
    cases hbind : Φ.binding P g.val with
    | none => rw [hbind] at hbi; exact absurd hbi id
    | some x =>
      obtain ⟨Φ', t⟩ := x
      rw [hbind] at hbi
      obtain ⟨b, hb⟩ := H.term (f := pl.frame) (a := pl.term) (by rw [hr]; simp)
        hbi.1 hbi.2
      exact ⟨b, _, .implicit hbind, by rw [ha]; exact hb.outcome,
        by rw [hr]; exact .cons hb .nil⟩
  | Root =>
    obtain ⟨imp, hg, ha, hr⟩ := hfollow
    cases hbind : Φ.binding P g.val with
    | some x => rw [hbind] at hbi; exact absurd hbi id
    | none =>
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp H.program.implicits
      obtain ⟨hgl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
      have hgt := List.getElem?_eq_getElem (l := P.implicits) (i := g.val) (by omega)
      have hwt := hget g.val hgl (by omega)
      have hcount : countAt p answer.frames.val 0#usize = 0 := by
        obtain ⟨root, hr', hrs, -⟩ := root_at H.isAnswer
        unfold scopeAt at hrs
        simp only [countAt, definitionAt, hr', hrs, definitionOf, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none]
      obtain ⟨b, hb⟩ := H.term (f := 0#usize) (a := (p.implicits.val[g.val]).root)
        (by rw [hr]; simp) .top (by rw [hcount]; exact hwt)
      exact ⟨b, _, .rootBinding hbind hgt, by rw [ha]; exact hb.outcome,
        by rw [hr]; exact .cons hb .nil⟩

theorem Here.foundBinder (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ) {k : Usize}
    (hterm : node.term = .Binder k) :
    Found p request answer P σ e reads (.term Φ (.binder k.val)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame', b, hf', hb, hforce⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  obtain ⟨hlen, hvars⟩ := H.variables hΦ
  have hk := (List.getElem?_eq_some_iff.mp hb).1
  have hv := List.getElem?_eq_getElem (l := Φ.bound) (i := k.val) (by omega)
  have ha := congrArg Prod.fst hforce
  have hr := congrArg Prod.snd hforce
  simp only at ha hr
  obtain ⟨a, rs, h1, h2, h3⟩ := H.forced (hvars k.val b _ hb hv) (by rw [hr])
  exact ⟨a, rs, .binder hv h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem field_parameter {i : Meaning.Instance} {D : Meaning.Definition} {label x : Nat}
    (hD : P.definitionOf i = some D) (h : D.field label = some (.parameter x)) :
    P.fieldSite i label = some (.parameter i x) := by
  unfold Meaning.Definition.field at h
  unfold Meaning.Program.fieldSite
  simp only [hD, Option.bind_eq_bind, Option.bind_some]
  split at h
  · next y hy =>
    rw [hy]
    obtain rfl : y = x := by simpa using h
    rfl
  · obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.mp h
    cases hr

theorem field_result {i : Meaning.Instance} {D : Meaning.Definition} {label r : Nat}
    {q : Meaning.Result} (hD : P.definitionOf i = some D)
    (h : D.field label = some (.result r)) (hq : D.results[r]? = some q) :
    P.fieldSite i label = some (.term i.frame q.body) := by
  unfold Meaning.Definition.field at h
  unfold Meaning.Program.fieldSite
  simp only [hD, Option.bind_eq_bind, Option.bind_some]
  split at h
  · simp at h
  · next hn =>
    rw [hn]
    obtain ⟨r', hr', hrr⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : r' = r := by simpa using hrr
    obtain ⟨hlt, hlab, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hr'
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    have : D.results.find? (fun x => decide (x.label = label)) = some D.results[r'] :=
      List.find?_eq_some_iff_getElem.mpr ⟨hlab, r', hlt, rfl, fun j hj => by
        simpa using hbefore j hj⟩
    simp only [this, Option.map_some]

theorem Here.foundProject (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a label : Usize} {ds : alloc.vec.Vec Usize} {t : Meaning.Term}
    (hterm : node.term = .Project a label ds)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.project t label.val)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨⟨operand, hop, hol, hof⟩, -⟩ := hty
  unfold Specification.Rule ProjectRule at hrule
  simp only at hrule
  have hq : (⟨e.place.frame, a⟩ : Place) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · obtain ⟨_, _, _, _, _, hr⟩ := hrule
      rw [hr]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  rcases H.instance hq hop hol hof hb with ⟨w, i, hsome, hwi, rfl⟩ | ⟨hnone, hbo⟩
  · rw [hsome] at hrule
    simp only at hrule
    obtain ⟨definition, f, hda, hfo, ha, hr⟩ := hrule
    obtain ⟨fj, dj, defj, hij⟩ := instance_is H.isAnswer hwi
    have hsame := hij.atFrame
    rw [hda] at hsame
    obtain rfl := Option.some.inj hsame
    obtain ⟨Dj, hDj, hDw⟩ := written_definition H.program hij.isOf
    have hPj : P.definitionOf i = some Dj := by
      unfold Meaning.Program.definitionOf
      rw [hij.index]
      exact hDj
    have hmade : ∀ {s c}, P.fieldSite i label.val = some s →
        IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨w, f.2.2⟩ s c →
        Found p request answer P σ e reads (.term Φ (.project t label.val)) := by
      intro s c hs hc
      exact ⟨_, _, .project (.value ⟨i, s, rfl, hs, rfl⟩),
        by rw [ha]; exact hc.outcome,
        by rw [hr]; exact .cons hb (.cons hc .nil)⟩
    rcases written_field hDw hfo with ⟨x, parameter, hx, hfx, hfield⟩ | ⟨r, o, hr', hfx, hfield⟩
    · obtain ⟨c, hc⟩ := H.site (q := ⟨w, f.2.2⟩) (by rw [hr]; simp)
        (.parameter hwi hda hx hfx)
      exact hmade (field_parameter hPj hfield) hc
    · obtain ⟨q, hq', -, hwb⟩ := written_result hDw hr'
      obtain ⟨c, hc⟩ := H.term (f := w) (a := f.2.2) (by rw [hr]; simp)
        (instance_frame hwi hij) (by rw [countAt_of hda, hfx]; exact hwb)
      exact hmade (field_result hPj hfield hq') hc
  · rw [hnone] at hrule
    simp only at hrule
    exact ⟨_, _, .project (.without hbo), by rw [hrule.1]; exact hb.outcome,
      by rw [hrule.2]; exact .cons hb .nil⟩

/-! ## Operators -/

theorem Here.foundPrimitive (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {ts : List Meaning.Term}
    (hterm : node.term = .Primitive (writtenOperator op) es) (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.primitive op ts)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applyBases (writtenOperator op)) (g := Meaning.applied P.precision op)
    (fun vs ws hv hfits hout => by
      rw [H.program.precision]
      exact apply_means hv hfits fun hmiss => hne (by
        unfold Specification.primitive
        rw [hout, hmiss]))
  exact ⟨a, rs, .primitive h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundJunction (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {β : Bool} {ts : List Meaning.Term}
    (hterm : node.term = .Junction β es) (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.junction β ts)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  simp only [Typed, hterm] at hty
  obtain ⟨a, rs, h1, h2, h3⟩ := joined_means (β := β) (α := analysisAt answer.entries.val)
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen)
    (fun i q s hq hs hm => H.operand hΦ hw i q s hq hs (by rw [hr]; exact hm))
    (fun q hq hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact H.boolean (by rw [hr]; exact hm) (hty.2 x hx))
  exact ⟨a, rs, .junction h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundChoose (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {df : Usize} {bs : alloc.vec.Vec Branch} {td : Meaning.Term}
    {ts : List (Meaning.Term × Meaning.Term)} (hterm : node.term = .Choose df bs)
    (hdw : WrittenTerm p (countAt p answer.frames.val e.place.frame) df td)
    (hlen : bs.val.length = ts.length)
    (hc : ∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
      ts[i]? = some x → WrittenTerm p (countAt p answer.frames.val e.place.frame) b.condition x.1)
    (hb : ∀ (i : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
      ts[i]? = some x → WrittenTerm p (countAt p answer.frames.val e.place.frame) b.body x.2) :
    Found p request answer P σ e reads (.term Φ (.choose td ts)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  simp only [Typed, hterm] at hty
  obtain ⟨a, rs, h1, h2, h3⟩ := chosen_means (α := analysisAt answer.entries.val) (P := P) (σ := σ)
    (p := p) (request := request) (frames := answer.frames.val)
    (reads := reads) (d := some ⟨e.place.frame, df⟩) (last := Meaning.Follows (.term Φ td))
    (fun hsub => by
      obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := df) (hsub (by simp)) hΦ hdw
      exact ⟨b, _, .mk, hb.outcome, .cons hb .nil⟩)
    (cs := (bs.val.map fun b =>
      ((⟨e.place.frame, b.condition⟩, ⟨e.place.frame, b.body⟩) : Place × Place)).reverse)
    (ss := (ts.map fun b => (Meaning.Site.term Φ b.1, Meaning.Site.term Φ b.2)).reverse)
    (by simpa using hlen) (by rw [hr])
    (fun i c t hci hti => by
      have hil := (List.getElem?_eq_some_iff.mp hci).1
      simp only [List.length_reverse, List.length_map] at hil
      rw [List.getElem?_reverse (by simpa using hil)] at hci
      rw [List.getElem?_reverse (by rw [List.length_map]; omega)] at hti
      rw [List.getElem?_map] at hci hti
      simp only [List.length_map] at hci hti
      obtain ⟨b, hbi, rfl⟩ := Option.map_eq_some_iff.mp hci
      rw [← hlen] at hti
      obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hti
      exact ⟨fun hm => ⟨H.term hm hΦ (hc _ b t hbi htt),
        H.boolean hm (hty.2 b (List.mem_of_getElem? hbi)).1⟩,
        fun hm => H.term hm hΦ (hb _ b t hbi htt)⟩)
  exact ⟨a, rs, .choose h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundProbe (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a : Usize} {t : Meaning.Term} (hterm : node.term = .Probe a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.isVeto t)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨ha, hr⟩ := hrule
  obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := a) (by rw [hr]; simp) hΦ hw
  exact ⟨_, _, .probe, by rw [ha]; exact probe_means hb.outcome,
    by rw [hr]; exact .cons hb .nil⟩

/-! ## Measures -/

/-- The owner that a term is, and what depends on it, at level 3. -/
theorem Here.owned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {o : Usize} {t : Meaning.Term} (hq : (⟨e.place.frame, o⟩ : Place) ∈ reads)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) o t) {path : Path}
    (hspells : OwnerSpells p o path)
    {rest : Option Meaning.Instance → Meaning.Outcome → List Meaning.Read → Prop}
    {a : Out} {rs : List Place}
    (hnone : instanceOf (analysisAt answer.entries.val ⟨e.place.frame, o⟩) = none →
      a = analysisAt answer.entries.val ⟨e.place.frame, o⟩ ∧ rs = [⟨e.place.frame, o⟩])
    (hsome : ∀ w i, instanceOf (analysisAt answer.entries.val ⟨e.place.frame, o⟩) = some w →
      WrittenInstance p request answer.frames.val w i →
      ∃ r : Out × List Place,
        (a, rs) = headed ⟨e.place.frame, o⟩ r ∧
        ∃ c qs, rest (some i) c qs ∧ WrittenOut p request answer.frames.val r.1 c ∧
          List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
            r.2 qs) :
    ∃ c qs, Meaning.Owned Φ (some t) rest c qs ∧ WrittenOut p request answer.frames.val a c ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) rs
        qs := by
  obtain ⟨⟨on, hon, hol, hof⟩, -⟩ := hspells
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  rcases H.instance hq hon hol hof hb with ⟨w, i, hs, hwi, rfl⟩ | ⟨hn, hbo⟩
  · obtain ⟨r, hh, c, qs, h1, h2, h3⟩ := hsome w i hs hwi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact ⟨_, _, .somebody rfl (.value ⟨i, rfl, h1⟩), h2,
      .cons hb h3⟩
  · obtain ⟨rfl, rfl⟩ := hnone hn
    exact ⟨_, _, .somebody rfl (.without hbo), hb.outcome, .cons hb .nil⟩

theorem Here.foundQuantity (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} {q : Quantity} (hterm : node.term = .Quantity q) (hown : q.owner = none) :
    Found p request answer P σ e reads
      (.term Φ (.quantity (rational q.number) q.family.val q.unit.val none)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule QuantityRule at hrule
  simp only [hown] at hrule
  refine ⟨_, [], .quantity (.nobody rfl (.literals rfl)), ?_, by rw [hrule.2]; exact .nil⟩
  have hs := scale_means (p := p) (request := request) H.program (frames := answer.frames.val)
    q.family [] .nil q.unit
  rw [hrule.1, hs]
  exact (inUnit_means fun _ => .measure)

theorem Here.foundOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {q : Quantity} {a : Usize} {t : Meaning.Term} (hterm : node.term = .Quantity q)
    (hown : q.owner = some a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads
      (.term Φ (.quantity (rational q.number) q.family.val q.unit.val (some t))) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨m, -, -, -, -, horig⟩ := hty
  rw [hown] at horig
  obtain ⟨path, -, hspells⟩ := horig
  unfold Specification.Rule QuantityRule at hrule
  simp only [hown] at hrule
  have hq : (⟨e.place.frame, a⟩ : Place) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · obtain ⟨_, -, hh⟩ := hrule
      have := congrArg Prod.snd hh
      simp only [headed] at this
      rw [this]; simp
  obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hw hspells (rs := reads)
    (a := analysisAt answer.entries.val e.place)
    (rest := fun w => Meaning.Sized P q.family.val [q.unit.val] (fun scale => some
      (Meaning.inUnit q.family.val w (rational q.number) (scale q.unit.val))) w)
    (fun hn => by rw [hn] at hrule; exact hrule)
    (fun w i hs hwi => by
      rw [hs] at hrule
      simp only at hrule
      obtain ⟨d, hod, hh⟩ := hrule
      refine ⟨_, hh, ?_⟩
      have hr := congrArg Prod.snd hh
      simp only [headed] at hr
      exact H.scaled hwi hod (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (fun s s' hss => ⟨_, rfl, by rw [hss]; exact inUnit_means fun _ => .owned hwi⟩))
  exact ⟨c, qs, .quantity h1, h2, h3⟩

theorem Here.foundMagnitude (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {m : Magnitude} {t : Meaning.Term} (hterm : node.term = .Magnitude m)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) m.measure t) :
    Found p request answer P σ e reads (.term Φ (.magnitude t m.family.val m.unit.val)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨-, mn, mt, hmn, hmt, -⟩ := hty
  unfold Specification.Rule MagnitudeRule at hrule
  simp only at hrule
  have hq : (⟨e.place.frame, m.measure⟩ : Place) ∈ reads := by
    split at hrule
    · obtain ⟨_, -, hh⟩ := hrule
      have := congrArg Prod.snd hh
      simp only [headed] at this
      rw [this]; simp
    · have := congrArg Prod.snd hrule
      simp only [headed] at this
      rw [this]; simp
    · rw [hrule.2]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  obtain ⟨e', he', hp⟩ := H.entry _ hq
  have hmeas := fun v => place_measure H.isAnswer he' (by rw [hp]; exact hmn) hmt (v := v)
  rw [hp] at hmeas
  rcases outcome_cases hb with ⟨hno, hbo⟩ | ⟨v, w, hout, rfl, hv⟩
  · have hrule : analysisAt answer.entries.val e.place =
          analysisAt answer.entries.val ⟨e.place.frame, m.measure⟩ ∧
        reads = [⟨e.place.frame, m.measure⟩] := by
      split at hrule
      · next h => exact absurd h (hno _)
      · next h => exact absurd h (hno _)
      · exact hrule
    exact ⟨_, _, .magnitude (.without hbo), by rw [hrule.1]; exact hb.outcome,
      by rw [hrule.2]; exact .cons hb .nil⟩
  · obtain ⟨q, F, ow, rfl⟩ := hmeas v hout
    rw [hout] at hrule
    cases hv with
    | measure =>
      simp only at hrule
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only [headed] at ha hr
      have hs := scale_means (p := p) (request := request) H.program (frames := answer.frames.val)
        m.family [] .nil m.unit
      refine ⟨_, _, .magnitude (.value ⟨_, _, _, rfl, .literals rfl⟩), ?_,
        by rw [hr]; exact .cons hb .nil⟩
      rw [ha, hs]
      exact (magnitudeIn_means)
    | owned hwi =>
      simp only at hrule
      obtain ⟨d, hod, hh⟩ := hrule
      have ha := congrArg Prod.fst hh
      have hr := congrArg Prod.snd hh
      simp only [headed] at ha hr
      obtain ⟨c, qs, h1, h2, h3⟩ := H.scaled hwi hod
        (g := fun scale => some (Meaning.magnitudeIn q (scale m.unit.val)))
        (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (fun s s' hss => ⟨_, rfl, by rw [hss]; exact magnitudeIn_means⟩)
      exact ⟨_, _, .magnitude (.value ⟨_, _, _, rfl, h1⟩),
        by rw [ha]; exact h2,
        by rw [hr]; exact .cons hb h3⟩

theorem Here.foundKeep (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {j : Usize} {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Keep j))
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.keep op ts j.val)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have ha := congrArg Prod.fst hrule
  have hr := congrArg Prod.snd hrule
  simp only at ha hr
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applySized (writtenOperator op) (.Keep j) none)
    (g := Meaning.kept' P.precision op j.val)
    (fun vs ws hvw hfits hout => by
      rw [H.program.precision]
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
              .waits ∅ →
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
  exact ⟨a, rs, .keep h1, by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem fresh_out {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w))
    {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (hvw : List.Forall₂ (WrittenValue p request answer.frames.val) vs ws)
    (hfits : ∀ v ∈ vs, AmountFits v)
    (hne : Specification.measured F owner (applyBases (writtenOperator op) vs) ≠
      .waits ∅) :
    ∃ o, Meaning.measured F.val w (Meaning.applied precision op ws) = some o ∧
      WrittenOut p request answer.frames.val
        (Specification.measured F owner (applyBases (writtenOperator op) vs)) o := by
  obtain ⟨o, ho, hwo⟩ := apply_means (op := op) hvw hfits (by
    intro hm
    rw [hm] at hne
    exact hne rfl)
  rw [ho]
  exact measured_means hw hwo hne

theorem total_out {F : Usize} {owner : Option Usize} {w : Option Meaning.Instance}
    (hw : ∀ q, WrittenValue p request answer.frames.val (.measure q F owner) (.measure q F.val w))
    {vs : List Val} {ws : List Meaning.Value}
    (hvw : List.Forall₂ (WrittenValue p request answer.frames.val) vs ws)
    (hne : Specification.measured F owner (foldOut .Add (.number 0) (vs.map Specification.base)) ≠
      .waits ∅) :
    ∃ o, Meaning.measured F.val w
        (Meaning.fold precision .add (.number 0) (ws.map Meaning.base)) = some o ∧
      WrittenOut p request answer.frames.val (Specification.measured F owner
        (foldOut .Add (.number 0) (vs.map Specification.base))) o := by
  obtain ⟨o, ho, hwo⟩ := fold_means (op := .add) (.inl rfl) (bases_means hvw) .number (by
    intro hm
    rw [show foldOut .Add _ _ = _ from hm] at hne
    exact hne rfl)
  rw [ho]
  exact measured_means hw hwo hne

theorem fresh_owner {op : Operator} {es : List Usize} {a : Usize} {m : MeasureType}
    (hm : MadeTyped p op es (some a) m) : ∃ path, OwnerSpells p a path := by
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

theorem Here.foundFresh (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {F : Usize} {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Fresh F none))
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.fresh op ts F.val none)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have ha := congrArg Prod.fst hrule
  have hr := congrArg Prod.snd hrule
  simp only at ha hr
  have hne := H.named
  rw [ha] at hne
  obtain ⟨a, rs, h1, h2, h3⟩ := H.strictly
    (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
    (by simpa using hlen) (H.operand hΦ hw) (by rw [hr])
    (f := applySized (writtenOperator op) (.Fresh F none) none)
    (g := fun ws => Meaning.measured F.val none (Meaning.applied P.precision op ws))
    (fun vs ws hvw hfits hout => by
      rw [H.program.precision]
      exact fresh_out (fun _ => .measure) hvw hfits (by rw [hout] at hne; exact hne))
  exact ⟨a, rs, .fresh (.nobody rfl h1), by rw [ha]; exact h2, by rw [hr]; exact h3⟩

theorem Here.foundFreshOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {op : Meaning.Operator} {F a' : Usize} {t' : Meaning.Term}
    {ts : List Meaning.Term}
    (hterm : node.term = .Sized (writtenOperator op) es (.Fresh F (some a')))
    (hlen : es.val.length = ts.length)
    (hwa : WrittenTerm p (countAt p answer.frames.val e.place.frame) a' t')
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.fresh op ts F.val (some t'))) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨m, -, -, hmade⟩ := hty
  obtain ⟨path, hspells⟩ := fresh_owner hmade
  unfold Specification.Rule SizedRule at hrule
  simp only at hrule
  have hq : (⟨e.place.frame, a'⟩ : Place) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · have := congrArg Prod.snd hrule
      simp only [headed] at this
      rw [this]; simp
  have hne := H.named
  obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hwa hspells (rs := reads)
    (a := analysisAt answer.entries.val e.place)
    (rest := fun w => Meaning.Strictly (ts.map fun t => .term Φ t)
      (fun vs => Meaning.measured F.val w (Meaning.applied P.precision op vs)))
    (fun hn => by rw [hn] at hrule; exact hrule)
    (fun w i hs hwi => by
      rw [hs] at hrule
      simp only at hrule
      refine ⟨_, hrule, ?_⟩
      have ha := congrArg Prod.fst hrule
      have hr := congrArg Prod.snd hrule
      simp only [headed] at ha hr
      rw [ha] at hne
      exact H.strictly
        (ps := es.val.map (⟨e.place.frame, ·⟩)) (ss := ts.map fun t => .term Φ t)
        (by simpa using hlen) (H.operand hΦ hw)
        (by rw [hr]; exact fun x hx => List.mem_cons_of_mem _ hx)
        (f := applySized (writtenOperator op) (.Fresh F (some a')) (some w))
        (fun vs ws hvw hfits hout => by
          rw [H.program.precision]
          exact fresh_out (owner := some w) (fun _ => .owned hwi) hvw hfits
            (by rw [hout] at hne; exact hne)))
  exact ⟨c, qs, .fresh h1, h2, h3⟩

/-! ## Values -/

theorem Here.foundList (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {es : alloc.vec.Vec Usize} {ts : List Meaning.Term} (hterm : node.term = .List es)
    (hlen : es.val.length = ts.length)
    (hw : ∀ (i : Nat) (a : Usize) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
      WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.list ts)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  refine found_nothing hrule.2 .list ?_
  rw [hrule.1]
  refine .value (.list (by simp [hlen]) fun k e' ℓ hk hℓ => ?_)
  rw [List.getElem?_map] at hk hℓ
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  exact .place hΦ (hw k a b ha hb)

theorem Here.foundSelf (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    (hterm : node.term = .Own) : Found p request answer P σ e reads (.term Φ .self) := by
  have hrule := H.rule
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp
  rw [← H.scope] at hsc
  obtain ⟨dn, hdn⟩ := Option.ne_none_iff_exists'.mp hsp
  obtain ⟨i, inst, d, D, hΦi, hwi, -⟩ := frame_is H.isAnswer H.program hΦ H.atFrame hsc hdn
  rw [hterm] at hrule
  obtain ⟨frame', hf', ha, hr⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  exact found_nothing hr (.self hΦi) (by rw [ha]; exact .value (.instance' hwi))

theorem Here.foundApply (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {a : Application} {args : List (Nat × Bool × Meaning.Term)}
    {providers : List (Nat × Meaning.Term)} (hterm : node.term = .Apply a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) e.place.term
      (.apply a.definition.val a.name.val args providers)) :
    Found p request answer P σ e reads
      (.term Φ (.apply a.definition.val a.name.val args providers)) := by
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame', w, hf', ha, hr, hmade⟩ := hrule
  rw [H.atFrame] at hf'
  obtain rfl := Option.some.inj hf'
  have hpart : (do
      let n ← frame.part
      let part ← request.parts.val[n.val]?
      let child ← part.children.val[a.name.val]?
      child) = frame.part.bind fun m => childOf request m.val a.name.val := by
    cases frame.part <;> rfl
  rw [hpart] at hmade
  exact found_nothing hr .apply (by
    rw [ha]
    exact .value (.instance' (.applied H.atTerm hterm H.atFrame hmade hΦ hw)))

theorem Here.foundEnd (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {last : Bool} {a : Usize} {t : Meaning.Term} (hterm : node.term = .End last a)
    (hw : WrittenTerm p (countAt p answer.frames.val e.place.frame) a t) :
    Found p request answer P σ e reads (.term Φ (.end last t)) := by
  have hrule := H.rule
  have hty := H.typed
  rw [hterm] at hrule
  simp only [Typed, hterm] at hty
  obtain ⟨ln, hln, hfits⟩ := hty
  unfold Specification.Rule EndRule at hrule
  simp only at hrule
  have hq : (⟨e.place.frame, a⟩ : Place) ∈ reads := by
    split at hrule
    · rw [hrule.2]; simp
    · rw [hrule.2]; simp
  obtain ⟨b, hb⟩ := H.term hq hΦ hw
  obtain ⟨e', he', hp⟩ := H.entry _ hq
  have hislist := fun v => place_list H.isAnswer he' (by rw [hp]; exact hln) hfits.1 (v := v)
  rw [hp] at hislist
  rcases outcome_cases hb with ⟨hno, hbo⟩ | ⟨v, w, hout, rfl, hv⟩
  · have hrule : analysisAt answer.entries.val e.place =
          analysisAt answer.entries.val ⟨e.place.frame, a⟩ ∧ reads = [⟨e.place.frame, a⟩] := by
      split at hrule
      · next h => exact absurd h (hno _)
      · exact hrule
    exact ⟨_, _, .end (.without hbo), by rw [hrule.1]; exact hb.outcome,
      by rw [hrule.2]; exact .cons hb .nil⟩
  · obtain ⟨es, rfl, hesl⟩ := hislist v hout
    rw [hout] at hrule
    simp only at hrule
    obtain ⟨ha, hr⟩ := hrule
    cases hv with
    | @list _ ls hl hel =>
      cases hpick : (if last then es.getLast? else es.head?) with
      | none =>
        rw [hpick] at ha hr
        simp only at ha hr
        have hnil : es = [] := by cases last <;> simpa using hpick
        subst hnil
        have : ls = [] := List.length_eq_zero_iff.mp hl.symm
        subst this
        refine ⟨_, _, .end (.value ⟨[], rfl, ?_⟩), by
          rw [ha]; exact .veto .listEmpty,
          by rw [hr]; exact .cons hb .nil⟩
        cases last <;> exact ⟨rfl, rfl⟩
      | some x =>
        rw [hpick] at ha hr
        simp only at ha hr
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
        obtain ⟨c, qs, h1, h2, h3⟩ := H.forced (hel n x _ hn1 hℓ)
          (by rw [hr]; exact fun _ h => List.mem_cons_of_mem _ h)
        refine ⟨_, _, .end (.value (o := c) (rs := qs) ⟨ls, rfl, ?_⟩),
          by rw [ha]; exact h2,
          by rw [hr]; exact .cons hb h3⟩
        rw [hn2, hℓ]
        exact h1

/-! ## Operators on lists -/

/-- A list operator with a body: the outcome of its list that is no value, or what there is of its
elements. -/
theorem Here.each (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {operator : ListOperator} {elist ebody escope : Usize} {t b : Meaning.Term}
    (hterm : node.term = .Each ⟨operator, elist, ebody, escope⟩)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    ∃ x, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
        ⟨e.place.frame, elist⟩ (.term Φ t) x ∧
      ((x.NoValue ∧ analysisAt answer.entries.val e.place =
          analysisAt answer.entries.val ⟨e.place.frame, elist⟩ ∧
        reads = [⟨e.place.frame, elist⟩]) ∨
      ∃ es ls ks, x = .value (.list ls) ∧
        WrittenValue p request answer.frames.val (.list es) (.list ls) ∧ ks.length = ls.length ∧
        (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
          WrittenFrame p request answer.frames.val k (Φ.extend ℓ) ∧
          countAt p answer.frames.val k = countAt p answer.frames.val e.place.frame) ∧
        (∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
          (⟨k, ebody⟩ : Place) ∈ reads →
          ∃ y, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨k, ebody⟩
            (.term (Φ.extend ℓ) b) y) ∧
        (∀ {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome},
          strictReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩)) ⊆ reads →
          (∀ vs ws, List.Forall₂ (WrittenValue p request answer.frames.val) vs ws →
            (∀ v ∈ vs, AmountFits v) →
            strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f = f vs →
            ∃ o, g ws = some o ∧ WrittenOut p request answer.frames.val (f vs) o) →
          ∃ a rs, Meaning.Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) g a rs ∧
            WrittenOut p request answer.frames.val
              (strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val)) f) a ∧
            List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
              (strictReads (analysisAt answer.entries.val) (ks.map (⟨·, ebody⟩))) rs) ∧
        analysisAt answer.entries.val e.place =
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).1 ∧
        reads = ⟨e.place.frame, elist⟩ ::
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2 ∧
        (∃ ln : Node, OperatorTyped p operator ln.ty ebody node.ty) ∧
        Φ.bound.length = (variablesOf p node.scope).length ∧ Φ ≠ .root ∧
        ∀ y, operator = .Find y → ∃ node' k, p.terms.val[y.val]? = some node' ∧
          node'.term = .Binder k ∧ k.val = (variablesOf p node.scope).length) := by
  have hrule := H.rule
  have hframe := H.atFrame
  have hty := H.typed
  obtain ⟨scope, hsc, -, hsp⟩ := (premises_term H.isAnswer.premises H.atTerm).1
  rw [hterm] at hsp hrule
  simp only [Typed, hterm] at hty
  obtain ⟨ln, hln, hll, -, -, hot⟩ := hty
  obtain ⟨⟨dn, hdn, hbs⟩, -, -, hvl, hfind⟩ := hsp
  unfold Specification.Rule EachRule at hrule
  simp only at hrule
  have hq : (⟨e.place.frame, elist⟩ : Place) ∈ reads := by
    split at hrule
    · obtain ⟨ks, -, -, hr⟩ := hrule; rw [hr]; simp
    · rw [hrule.2]; simp
  obtain ⟨x, hx⟩ := H.term hq hΦ hwl
  refine ⟨x, hx, ?_⟩
  obtain ⟨e', he', hp⟩ := H.entry _ hq
  have hislist := fun v => place_list H.isAnswer he' (by rw [hp]; exact hln) hll (v := v)
  rw [hp] at hislist
  rcases outcome_cases hx with ⟨hno, hxo⟩ | ⟨v, w, hout, hxo, hv⟩
  · refine .inl ⟨hxo, ?_⟩
    split at hrule
    · next h => exact absurd h (hno _)
    · exact hrule
  · obtain ⟨es, rfl, hesl⟩ := hislist v hout
    rw [hout] at hrule
    simp only at hrule
    obtain ⟨ks, ⟨hkl, hkf⟩, ha, hr⟩ := hrule
    cases hv with
    | @list _ ls hl hel =>
      have hsc' : scopeAt p frame = some scope := by
        unfold scopeAt
        rw [H.scope]
        exact hsc
      obtain ⟨_, _, d, D, hΦi, _, hii, hcount, -, hda, -⟩ :=
        frame_is H.isAnswer H.program hΦ hframe hsc' hdn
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
        obtain ⟨f, caller, hf, hcaller, hfs, hfi, -, hfimp, -, y, hfv, hfx⟩ :=
          hkf u k _ hk hex
        rw [hframe] at hcaller
        obtain rfl := Option.some.inj hcaller
        have hbsc : scopeAt p f = some (.Body e.place.term dn) := by
          unfold scopeAt
          rw [hfs]
          exact hbs
        refine ⟨written_extend hΦ hframe hsc' hdn (fun root hr' => ?_) hf hbsc hfi hfimp hfv
          (by rw [hfx]; exact hel _ _ _ hex hℓ), ?_⟩
        · obtain ⟨root', hr'', hrs, -⟩ := root_at H.isAnswer
          rw [hr''] at hr'
          obtain rfl := Option.some.inj hr'
          exact hrs
        · rw [hcount]
          exact countAt_of (definitionAt_scope hf hbsc rfl hii.isOf)
      have hkll : ks.length = ls.length := hkl.trans hl
      have hbody : ∀ (j : Nat) k ℓ, ks[j]? = some k → ls[j]? = some ℓ →
          (⟨k, ebody⟩ : Place) ∈ reads →
          ∃ y, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val) ⟨k, ebody⟩
            (.term (Φ.extend ℓ) b) y := by
        intro j k ℓ hk hℓ hm
        obtain ⟨hwf, hc⟩ := hframes j k ℓ hk hℓ
        exact H.term hm hwf (by rw [hc]; exact hwb)
      have hcountv : Φ.bound.length = (variablesOf p node.scope).length := by
        obtain ⟨scope', hok⟩ := H.isAnswer.framesOk.each _ frame hframe
        rw [← H.scope, ← (H.variables hΦ).1]
        exact hok.bounds.count
      refine .inr ⟨es, ls, ks, hxo, .list hl hel, hkll, hframes, hbody, ?_, ha, hr, ⟨ln, hot⟩,
        hcountv, by rintro rfl; simp [Meaning.Frame.inst] at hΦi, fun y hy => by
          subst hy; exact hfind.2⟩
      intro f g hsub hfg
      refine H.strictly (by simp [hkll]) (fun n q s hqq hs hm => ?_) hsub hfg
      rw [List.getElem?_map] at hqq hs
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
      obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact hbody n k ℓ hk hℓ hm

theorem Here.foundEach (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {operator : ListOperator} {elist ebody escope : Usize} {op : Meaning.ListOperator}
    {t b : Meaning.Term} (hterm : node.term = .Each ⟨operator, elist, ebody, escope⟩)
    (hop : WrittenList operator op)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.each op t b)) := by
  obtain ⟨x, hx, ⟨hxo, ha, hr⟩ | ⟨es, ls, ks, rfl, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    ⟨ln, hot⟩, hcountv, hroot, hfind⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .each (.without hxo), by rw [ha]; exact hx.outcome,
      by rw [hr]; exact .cons hx .nil⟩
  · have hne := H.named
    rw [ha] at hne
    have hsub : ∀ r ∈ (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2,
        r ∈ reads := by rw [hr]; exact fun r h => List.mem_cons_of_mem _ h
    have hmade : (∃ c qs, Meaning.Each' P Φ b ls op c qs ∧
        WrittenOut p request answer.frames.val
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).1 c ∧
        List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
          (eachOf (analysisAt answer.entries.val) e.place.frame operator es ks ebody).2 qs) →
        Found p request answer P σ e reads (.term Φ (.each op t b)) := by
      rintro ⟨c, qs, h1, h2, h3⟩
      exact ⟨_, _, .each (.value ⟨ls, rfl, h1⟩),
        by rw [ha]; exact h2,
        by rw [hr]; exact .cons hx h3⟩
    clear ha hr
    refine hmade ?_
    cases hop with
    | map =>
      refine ⟨_, _, .map, .value (.list (by simp [hkll]) fun n x ℓ' hx hℓ' => ?_), .nil⟩
      rw [List.getElem?_map] at hx hℓ'
      obtain ⟨q, hqq, rfl⟩ := Option.map_eq_some_iff.mp hx
      rw [List.getElem?_map] at hqq
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
      obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hℓ'
      obtain ⟨hwf, hc⟩ := hframes n k ℓ hk hℓ
      exact .place hwf (by rw [hc]; exact hwb)
    | filter =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := fun vs => .value (.list (keepElements es vs)))
        (g := Meaning.collect P.precision .filter ls) hsub
        (fun vs ws hvw _ _ =>
          ⟨_, rfl, .value (forall_list (kept_means hvw (list_forall hlistv)))⟩)
      exact ⟨c, qs, .collect (.inl rfl) h1, h2, h3⟩
    | @sort descending =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := sortOut descending es)
        (g := Meaning.collect P.precision (.sort descending) ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, sort_means hlistv hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inl ⟨_, rfl⟩)) h1, h2, h3⟩
    | @sum kind =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk
        (f := sumOut (.Amount (writtenAmount kind)) none)
        (g := Meaning.collect P.precision (.sum kind) ls) hsub
        (fun vs ws hvw _ hout => by
          rw [H.program.precision]
          exact fold_means (op := .add) (.inl rfl) hvw amount_means fun hmiss =>
            hne (hout.trans hmiss))
      exact ⟨c, qs, .collect (.inr (.inr (.inl ⟨_, rfl⟩))) h1, h2, h3⟩
    | @product kind =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := fun vs =>
          if vs = [] then .veto .ListEmpty else
            foldOut .Multiply (amount (writtenAmount kind) 1) vs)
        (g := Meaning.collect P.precision (.product kind) ls) hsub
        (fun vs ws hvw _ hout => by
          rw [H.program.precision]
          unfold Meaning.collect
          simp only
          cases hvw with
          | nil =>
            exact ⟨_, ite_eq_left rfl, by
              rw [ite_eq_left rfl]; exact .veto .listEmpty⟩
          | cons hx hxs =>
            simp only [reduceCtorEq, ite_false]
            refine fold_means (op := .multiply) (.inr rfl) (.cons hx hxs) amount_means
              fun hmiss => hne ?_
            exact hout.trans ((ite_eq_right (by simp)).trans hmiss))
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) h1, h2, h3⟩
    | unique =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := Specification.uniqueOut)
        (g := Meaning.collect P.precision .unique ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, unique_means hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inr (.inl rfl))))) h1, h2, h3⟩
    | index =>
      obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := Specification.indexOut)
        (g := Meaning.collect P.precision .index ls) hsub
        (fun vs ws hvw _ _ => ⟨_, rfl, index_means hvw⟩)
      exact ⟨c, qs, .collect (.inr (.inr (.inr (.inr (.inr rfl))))) h1, h2, h3⟩
    | @junction β =>
      obtain ⟨c, qs, h1, h2, h3⟩ := joined_means (β := β)
        (ps := ks.map (⟨·, ebody⟩)) (ss := ls.map fun ℓ => Meaning.Site.term (Φ.extend ℓ) b)
        (α := analysisAt answer.entries.val) (P := P) (σ := σ) (p := p)
        (request := request) (frames := answer.frames.val) (by simp [hkll])
        (fun n q y hqq hy hm => by
          rw [List.getElem?_map] at hqq hy
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hqq
          obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
          exact hbody n k ℓ hk hℓ (hsub _ hm))
        (fun q hqq hm => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hqq
          exact H.boolean (hsub _ hm) hot.2)
      exact ⟨c, qs, .quantifier h1, h2, h3⟩
    | @find y =>
      obtain ⟨yn, yk, hyn, hyt, hyk⟩ := hfind y rfl
      obtain ⟨c, qs, h1, h2, h3⟩ := chosen_means (α := analysisAt answer.entries.val) (P := P)
        (σ := σ) (p := p) (request := request) (frames := answer.frames.val) (reads := reads)
        (d := none) (last := fun o rs => o = .veto .noMatch ∧ rs = [])
        (fun _ => ⟨_, _, ⟨rfl, rfl⟩, .veto .noMatch, .nil⟩)
        (cs := ks.map fun k => (⟨k, ebody⟩, ⟨k, y⟩))
        (ss := ls.map fun ℓ => (Meaning.Site.term (Φ.extend ℓ) b,
          Meaning.Site.term (Φ.extend ℓ) (.binder Φ.bound.length)))
        (by simp [hkll]) hsub
        (fun n c y' hcc hy => by
          rw [List.getElem?_map] at hcc hy
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hcc
          obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp hy
          refine ⟨fun hm => ⟨hbody n k ℓ hk hℓ hm, H.boolean hm hot.2⟩, fun hm => ?_⟩
          obtain ⟨hwf, -⟩ := hframes n k ℓ hk hℓ
          exact H.term hm hwf (by rw [hcountv, ← hyk]; exact .binder hyn hyt))
      exact ⟨c, qs, .find h1, h2, h3⟩

theorem Here.foundTotal (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {F elist ebody escope : Usize} {t b : Meaning.Term}
    (hterm : node.term = .Each ⟨.Sum (.Loose F), elist, ebody, escope⟩)
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.total F.val none t b)) := by
  obtain ⟨x, hx, ⟨hxo, ha, hr⟩ | ⟨es, ls, ks, rfl, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    -⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .total (.without hxo), by rw [ha]; exact hx.outcome,
      by rw [hr]; exact .cons hx .nil⟩
  · have hne := H.named
    rw [ha] at hne
    obtain ⟨c, qs, h1, h2, h3⟩ := hwalk (f := sumOut (.Loose F) none)
      (g := fun ws => Meaning.measured F.val none
        (Meaning.fold P.precision .add (.number 0) (ws.map Meaning.base)))
      (fun q hq => by rw [hr]; exact List.mem_cons_of_mem _ hq)
      (fun vs ws hvw _ hout => by
        rw [H.program.precision]
        refine total_out (owner := none) (fun _ => .measure) hvw ?_
        change strict _ _ ≠ _ at hne
        rw [hout] at hne
        exact hne)
    exact ⟨_, _, .total (.value ⟨ls, rfl, .nobody rfl h1⟩),
      by rw [ha]; exact h2,
      by rw [hr]; exact .cons hx h3⟩

theorem Here.foundTotalOwned (H : Here p limits request answer P σ e reads node frame)
    {Φ : Meaning.Frame} (hΦ : WrittenFrame p request answer.frames.val e.place.frame Φ)
    {F a' elist ebody escope : Usize} {t' t b : Meaning.Term}
    (hterm : node.term = .Each ⟨.Sum (.Owned F a'), elist, ebody, escope⟩)
    (hwa : WrittenTerm p (countAt p answer.frames.val e.place.frame) a' t')
    (hwl : WrittenTerm p (countAt p answer.frames.val e.place.frame) elist t)
    (hwb : WrittenTerm p (countAt p answer.frames.val e.place.frame) ebody b) :
    Found p request answer P σ e reads (.term Φ (.total F.val (some t') t b)) := by
  obtain ⟨x, hx, ⟨hxo, ha, hr⟩ | ⟨es, ls, ks, rfl, hlistv, hkll, hframes, hbody, hwalk, ha, hr,
    ⟨ln, hot⟩, -⟩⟩ := H.each hΦ hterm hwl hwb
  · exact ⟨_, _, .total (.without hxo), by rw [ha]; exact hx.outcome,
      by rw [hr]; exact .cons hx .nil⟩
  · have hne := H.named
    rw [ha] at hne
    obtain ⟨m, -, -, ⟨path, -, hspells⟩, -⟩ := hot
    have hq : (⟨e.place.frame, a'⟩ : Place) ∈ reads := by
      rw [hr]
      simp only [eachOf, sumRule]
      split <;> simp [headed]
    obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hΦ hq hwa hspells
      (rest := fun w => Meaning.Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b)
        (fun vs => Meaning.measured F.val w
          (Meaning.fold P.precision .add (.number 0) (vs.map Meaning.base))))
      (a := (eachOf (analysisAt answer.entries.val) e.place.frame (.Sum (.Owned F a')) es ks
        ebody).1)
      (rs := (eachOf (analysisAt answer.entries.val) e.place.frame (.Sum (.Owned F a')) es ks
        ebody).2)
      (fun hn => by simp only [eachOf, sumRule, hn, and_self])
      (fun w i hs hwi => by
        simp only [eachOf, sumRule, hs, headed] at hne hr ⊢
        refine ⟨(strict ((ks.map (⟨·, ebody⟩)).map (analysisAt answer.entries.val))
          (sumOut (.Owned F a') (some w)), strictReads (analysisAt answer.entries.val)
            (ks.map (⟨·, ebody⟩))), rfl, hwalk (f := sumOut (.Owned F a') (some w)) (fun q hq => by
          rw [hr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) ?_⟩
        intro vs ws hvw _ hout
        rw [H.program.precision]
        refine total_out (owner := some w) (fun _ => .owned hwi) hvw ?_
        rw [hout] at hne
        exact hne)
    exact ⟨_, _, .total (.value ⟨ls, rfl, h1⟩),
      by rw [ha]; exact h2,
      by rw [hr]; exact .cons hx h3⟩

/-! ## Request values and parameters -/

/-- What the parameter of a written instance is. -/
structure Placed (p : Program) (request : Request) (frames : List Frame) (P : Meaning.Program)
    (σ : Meaning.Request) (φ : Usize) (i : Meaning.Instance) (frame : Frame)
    (definition : Definition) (x : Usize) (parameter : Parameter) (D : Meaning.Definition)
    (q : Meaning.Parameter) (d : Usize) : Prop where
  inst : WrittenInstance p request frames φ i
  isIn : InstanceIs p request frames φ i frame d definition
  at' : definition.parameters.val[x.val]? = some parameter
  ofP : P.definitionOf i = some D
  atP : D.parameters[x.val]? = some q
  written : WrittenParameter p definition.parameters.val.length parameter q
  key : ∀ key, Specification.KeyOf p request frames ⟨φ, parameter.term⟩ key ↔
    key = i.path ++ [.label q.label]
  given' : match givenIn request frame.part x, σ (i.path ++ [.label q.label]) with
    | none, none => True
    | some g, some v => WrittenGiven (measureOf parameter.declared ≠ none) g v
    | _, _ => False

theorem placed (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) {φ : Usize} {i : Meaning.Instance}
    (hi : WrittenInstance p request answer.frames.val φ i) {definition : Definition}
    (hd : definitionAt p answer.frames.val φ = some definition) {x : Nat} {parameter : Parameter}
    (hx : definition.parameters.val[x]? = some parameter) :
    ∃ (frame : Frame) (u : Usize) (D : Meaning.Definition) (q : Meaning.Parameter) (d : Usize),
      u.val = x ∧
        Placed p request answer.frames.val P σ φ i frame definition u parameter D q d := by
  obtain ⟨frame, d, definition', hii⟩ := instance_is h hi
  have hsame := hii.atFrame
  rw [hd] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨u, rfl⟩ := exists_index definition.parameters (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨D, hDn, hD⟩ := written_definition hP hii.isOf
  obtain ⟨q, hq, hw⟩ := written_parameter hD hx
  have hgiven := hσ.2 _ _ _ _ u parameter hii.part hii.isOf hx
  rw [hw.label] at hgiven
  refine ⟨frame, u, D, q, d, rfl, hi, hii, hx, ?_, hq, hw, fun key => ?_, hgiven⟩
  · unfold Meaning.Program.definitionOf
    rw [hii.index]
    exact hDn
  · rw [key_of h hi hii hx, hw.label]

theorem Here.foundGiven (H : Here p limits request answer P σ e reads node frame)
    {i : Meaning.Instance} {frame' : Frame} {definition : Definition} {x : Usize}
    {parameter : Parameter} {D : Meaning.Definition} {q : Meaning.Parameter} {dn : Usize}
    (hp : Placed p request answer.frames.val P σ e.place.frame i frame' definition x parameter D q
      dn) (hpl : e.place.term = parameter.given) :
    Found p request answer P σ e reads (.given i x.val) := by
  have hframe := hp.isIn.at'
  have hsame := hframe
  rw [H.atFrame] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨hscoped, -, htyped⟩ := premises_definition H.isAnswer.premises hp.isIn.isOf
  obtain ⟨-, -, -, -, -, hparams, -⟩ := hscoped
  obtain ⟨-, ⟨node', hn, -, hterm⟩, -⟩ := hparams x parameter hp.at'
  rw [← hpl, H.atTerm] at hn
  obtain rfl := Option.some.inj hn
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame'', definition', parameter', hf', hdef', hx', hrule⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hp.isIn.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  rw [hp.at'] at hx'
  obtain rfl := Option.some.inj hx'
  have hgivenPart : provided request frame x = givenIn request frame.part x := rfl
  rw [hgivenPart] at hrule
  have hgiven := hp.given'
  have hw := hp.written
  have hfi := instance_frame hp.inst hp.isIn
  have hcount := countAt_of hp.isIn.atFrame
  -- the offset of the request
  have hoffset : (offsetOf request.instant).val = σ.instant.offset := by
    rw [← H.data.1, offset_means]
  have hvalid := offset_valid H.isAnswer.instant_valid
  have hmade : ∀ {a rs}, Meaning.Provides P σ i q a rs →
      WrittenOut p request answer.frames.val (analysisAt answer.entries.val e.place) a →
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val)) reads
        rs → Found p request answer P σ e reads (.given i x.val) := fun h1 h2 h3 =>
    ⟨_, _, .given hp.ofP hp.atP h1, h2, h3⟩
  cases hg : givenIn request frame.part x with
  | none =>
    rw [hg] at hgiven hrule
    have hs : σ (i.path ++ [.label q.label]) = none := by
      cases hs : σ (i.path ++ [.label q.label]) with
      | none => rfl
      | some v => rw [hs] at hgiven; exact absurd hgiven id
    simp only at hrule
    obtain ⟨rfl, hrule⟩ := hrule
    cases hlist : q.list with
    | true =>
      have hne : parameter.declared.list ≠ none := by
        have := hw.list
        rw [hlist] at this
        exact Option.isSome_iff_ne_none.mp this
      simp only [hne, ite_false] at hrule
      exact hmade (.noElements hs hlist)
        (by rw [hrule]; exact .value (.list rfl (by simp))) .nil
    | false =>
      have heq : parameter.declared.list = none := by
        have := hw.list
        rw [hlist] at this
        simpa using this
      simp only [heq, ite_true] at hrule
      refine hmade (.nothing hs hlist) ?_ .nil
      rw [hrule]
      exact written_lack hp.key .Missing
  | some g =>
    rw [hg] at hgiven hrule
    cases hs : σ (i.path ++ [.label q.label]) with
    | none => rw [hs] at hgiven; exact absurd hgiven id
    | some v =>
      rw [hs] at hgiven
      simp only at hgiven
      have hnotrows : (∀ ns, g ≠ .Rows ns) → (∀ n, g ≠ .Invalid n) →
          Found p request answer P σ e reads (.given i x.val) := by
        intro hnr hni
        have hrule' : match measureOf parameter.declared with
            | some m => GivenMeasure p answer.frames.val (analysisAt answer.entries.val)
                e.place (offsetOf request.instant) m.family parameter.owner g
                (analysisAt answer.entries.val e.place) reads
            | none => (analysisAt answer.entries.val e.place) =
                givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g ∧
                reads = [] := by
          cases g with
          | Rows ns => exact absurd rfl (hnr ns)
          | Invalid n => exact absurd rfl (hni n)
          | Item _ => exact hrule
          | List _ => exact hrule
        have hitems : v.Items := by
          cases hgiven with
          | item _ => trivial
          | list _ => trivial
          | rows => exact absurd rfl (hnr _)
          | invalid => exact absurd rfl (hni _)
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
            hoffset hvalid (fun _ => .measure) (fun _ => rfl) hgiven hnr hni
          exact hmade (.plain hs hqn (no_units (by simp) hgiven) ho)
            (by rw [hrule'.1]; exact hwo) (by rw [hrule'.2]; exact .nil)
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
                  (fun u => scale_means (request := request) H.program
                    (frames := answer.frames.val) m.family [] .nil u) hgiven hnr hni
                exact hmade (.measures hs hitems hqs (.nobody rfl (.literals ho)))
                  (by rw [hrule'.1]; exact hwo) (by rw [hrule'.2]; exact .nil)
            | some a =>
              rw [hown] at hrule' howner'
              cases ω with
              | none => exact absurd howner' id
              | some t =>
                simp only at hrule' howner'
                obtain ⟨-, -, hmeas, -⟩ := htyped.1 parameter (List.mem_of_getElem? hp.at')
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
                have hq' : (⟨e.place.frame, a⟩ : Place) ∈ reads := by
                  split at hrule'
                  · rw [hrule'.2]; simp
                  · obtain ⟨_, -, hh⟩ := hrule'
                    have := congrArg Prod.snd hh
                    simp only [headed] at this
                    rw [this]
                    exact List.mem_cons_self
                obtain ⟨c, qs, h1, h2, h3⟩ := H.owned hfi hq' (by rw [hcount]; exact howner')
                  hspells (rs := reads) (a := analysisAt answer.entries.val e.place)
                  (rest := fun w => Meaning.Sized P m.family.val v.units
                    (fun scale => Meaning.givenOut σ.instant.offset m.family.val w scale v) w)
                  (fun hn => by rw [hn] at hrule'; exact hrule')
                  (fun w i' hsome hwi' => by
                    rw [hsome] at hrule'
                    simp only at hrule'
                    obtain ⟨d', hod, hh⟩ := hrule'
                    refine ⟨_, hh, ?_⟩
                    have hr := congrArg Prod.snd hh
                    simp only [headed] at hr
                    rw [← units_means hgiven]
                    exact H.scaled hwi' hod
                      (by rw [hr]; exact fun y hy => List.mem_cons_of_mem _ hy)
                      (fun s s' hss => given_out_means (p := p) (request := request)
                        (frames := answer.frames.val)
                        (reader := ⟨m.family, some w, s, offsetOf request.instant⟩)
                        hoffset hvalid (fun _ => .owned hwi') hss hgiven hnr hni))
                exact hmade (.measures hs hitems hqs h1) h2 h3
      cases hgiven with
      | item _ => exact hnotrows (fun ns => by simp) fun n => by simp
      | list _ => exact hnotrows (fun ns => by simp) fun n => by simp
      | invalid =>
        obtain ⟨rfl, hval⟩ := hrule
        exact hmade (.invalid hs) (by rw [hval]; exact written_lack hp.key .Shape) .nil
      | @rows ns =>
        obtain ⟨rfl, d', is, hrd, ⟨hisl, hisi⟩, hval⟩ := hrule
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
        refine hmade (.rows hs hqr hqn) ?_ .nil
        rw [hval]
        refine .value (.list (by simp [Meaning.Instance.rows, hisl])
          fun n x' ℓ hx' hℓ => ?_)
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
        exact .ready (.instance' (.row (place := e.place) (x := x.val)
          hframe hp.isIn.atFrame hp.at' hpl hmade hfi))

theorem Here.foundParameter (H : Here p limits request answer P σ e reads node frame)
    {i : Meaning.Instance} {frame' : Frame} {definition : Definition} {x : Usize}
    {parameter : Parameter} {D : Meaning.Definition} {q : Meaning.Parameter} {dn : Usize}
    (hp : Placed p request answer.frames.val P σ e.place.frame i frame' definition x parameter D q
      dn) (hpl : e.place.term = parameter.term) :
    Found p request answer P σ e reads (.parameter i x.val) := by
  have hframe := hp.isIn.at'
  have hsame := hframe
  rw [H.atFrame] at hsame
  obtain rfl := Option.some.inj hsame
  obtain ⟨hscoped, -, -⟩ := premises_definition H.isAnswer.premises hp.isIn.isOf
  obtain ⟨-, -, -, -, -, hparams, -⟩ := hscoped
  obtain ⟨⟨node', hn, -, hterm⟩, -, -, hkind, -, -⟩ := hparams x parameter hp.at'
  rw [← hpl, H.atTerm] at hn
  obtain rfl := Option.some.inj hn
  have hrule := H.rule
  rw [hterm] at hrule
  obtain ⟨frame'', definition', parameter', hf', hdef', hx', hrest⟩ := hrule
  rw [hframe] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hp.isIn.atFrame] at hdef'
  obtain rfl := Option.some.inj hdef'
  rw [hp.at'] at hx'
  obtain rfl := Option.some.inj hx'
  have hplace : e.place = ⟨e.place.frame, parameter.term⟩ := by
    rw [← hpl]
  have hgivenPart : provided request frame x = givenIn request frame.part x := rfl
  have hgiven := hp.given'
  have hw := hp.written
  have hfi := instance_frame hp.inst hp.isIn
  have hcount := countAt_of hp.isIn.atFrame
  have hsub : (Specification.raw p request (analysisAt answer.entries.val) frame
      parameter e.place x).reads ⊆ reads := by
    rcases hrest with ⟨-, -, hr⟩ | ⟨v, k, -, -, -, -, hr⟩
    · rw [hr]
    · rw [hr]; exact fun _ h => List.mem_append_left _ h
  -- what the parameter is before its predicates
  have hraw : ∃ a rs f, Meaning.Gives' σ i x.val q f a rs ∧
      WrittenOut p request answer.frames.val (Specification.raw p request
        (analysisAt answer.entries.val) frame parameter e.place x).outcome a ∧
      List.Forall₂ (ReadIs p request answer.frames.val P σ (analysisAt answer.entries.val))
        (Specification.raw p request (analysisAt answer.entries.val) frame parameter e.place
          x).reads rs ∧
      ∀ m : Usize, WrittenOut p request answer.frames.val (refusal e.place
        (Specification.raw p request (analysisAt answer.entries.val) frame parameter e.place
          x).provided m) (f m.val) := by
    unfold Specification.raw at hsub ⊢
    rcases written_argument H.isAnswer hp.inst hframe x with ⟨harg, hnarg⟩ |
      ⟨place, Φa, ta, harg, hsarg, hΦa, hwa⟩
    · simp only [harg, hgivenPart] at hsub ⊢
      have hsite : WrittenSite p request answer.frames.val ⟨e.place.frame, parameter.given⟩
          (.given i x.val) := .given hp.inst hp.isIn.atFrame hp.at' rfl
      cases hg : givenIn request frame.part x with
      | some g =>
        rw [hg] at hgiven
        simp only [hg] at hsub ⊢
        cases hs : σ (i.path ++ [.label q.label]) with
        | none => rw [hs] at hgiven; exact absurd hgiven id
        | some v =>
          obtain ⟨b, hb⟩ := H.site (hsub (by simp)) hsite
          refine ⟨b, _, _, .request hnarg hs, hb.outcome, .cons hb .nil, fun m => ?_⟩
          simp only [refusal, ite_true, Meaning.ofData]
          exact written_lack (by rw [hplace]; exact hp.key) (.Refused m)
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
            obtain ⟨b, hb⟩ := H.term (f := e.place.frame) (a := a) (hsub (by simp)) hfi
              (by rw [hcount]; exact hdefault)
            exact ⟨b, _, _, .default hnarg hs hqd, hb.outcome, .cons hb .nil,
              fun m => .veto .program⟩
        | none =>
          rw [hdf] at hdefault
          simp only [hdf] at hsub ⊢
          have hqd : q.default = none := by
            cases hqd : q.default with
            | none => rfl
            | some t => rw [hqd] at hdefault; exact absurd hdefault id
          obtain ⟨b, hb⟩ := H.site (hsub (by simp)) hsite
          exact ⟨b, _, _, .nothing hnarg hs hqd, hb.outcome, .cons hb .nil,
            fun m => .veto .program⟩
    · simp only [harg] at hsub ⊢
      obtain ⟨b, hb⟩ := H.term (f := place.frame) (a := place.term) (hsub (by simp))
        hΦa hwa
      exact ⟨b, _, _, .argument hsarg, hb.outcome, .cons hb .nil,
        fun m => .veto .program⟩
  obtain ⟨a, rs, f, hgives, hwa, hrs, href⟩ := hraw
  rcases hrest with ⟨hstop, ha, hr⟩ | ⟨v, k, hv, hne, hpred, ha, hr⟩
  · refine ⟨a, rs, .parameter hp.ofP hp.atP hgives ?_, by rw [ha]; exact hwa,
      by rw [hr]; exact hrs⟩
    refine hstop.imp (fun hno => written_noValue hwa hno) fun hnone => ?_
    have := hw.predicates.length_eq
    rw [hnone] at this
    exact List.length_eq_zero_iff.mp this.symm
  · rw [hv] at hwa
    cases hwa with
    | @value _ v' hvw =>
      obtain ⟨fk, caller, hfk, hcaller, hks, hki, -, hkimp, -, w, hkv, hkw⟩ := hpred
      have hkind' : scopeAt p fk = some (.Predicate dn x) := by
        unfold scopeAt
        rw [hks]
        exact hkind
      rw [hframe] at hcaller
      obtain rfl := Option.some.inj hcaller
      have hk : WrittenFrame p request answer.frames.val k (.mk i [.ready v']) := by
        refine .mk hfk hkind' rfl (by rw [hki]; exact hframe) hkimp
          (by rw [hki]; exact hp.inst) (by rw [hkv]; rfl) ?_
        intro n b v1 hb hv1
        rw [hkv] at hb
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv1
          subst hb hv1
          rw [bound, hkw]
          exact .ready hvw
        | succ n => simp at hb
      have hkd : countAt p answer.frames.val k = definition.parameters.val.length :=
        countAt_of (definitionAt_scope hfk hkind' rfl hp.isIn.isOf)
      generalize hprov : (Specification.raw p request (analysisAt answer.entries.val) frame
        parameter e.place x).provided = provided at href ha hr
      have hplen := hw.predicates.length_eq
      obtain ⟨os, o, ⟨qs, h1, h2⟩, hst, ho⟩ := strict_means (p := p) (request := request)
        (frames := answer.frames.val)
        (checked_walk (P := P) (σ := σ) (α := analysisAt answer.entries.val) (k := k) (i := i)
          (v := v') (refused := fun c => refusal e.place provided c.message) (f := f))
        (rs := parameter.predicates.val.map fun c => Specification.check
          (refusal e.place provided c.message) (analysisAt answer.entries.val ⟨k, c.condition⟩))
        (ts := parameter.predicates.val.zip q.predicates) (by simp [hplen])
        (fun n a t ha' ht hbefore => by
          rw [List.getElem?_map] at ha'
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ha'
          obtain ⟨hc', hct⟩ := List.getElem?_zip_eq_some.mp ht
          rw [hc] at hc'
          have hc' := Option.some.inj hc'
          obtain ⟨hm, hcond⟩ := get_of_forall hw.predicates hc hct
          have hread := read_before (stops := fun c : Predicate => (Specification.check
              (refusal e.place provided c.message)
              (analysisAt answer.entries.val ⟨k, c.condition⟩)).IsVeto) hc
            (fun b hb => hbefore _ (by rw [← List.map_take]; exact List.mem_map_of_mem hb))
          obtain ⟨o', ho'⟩ := H.term (f := k) (a := c.condition)
            (by rw [hr]; exact List.mem_append_right _ (List.mem_map_of_mem hread)) hk
            (by rw [hkd]; exact hcond)
          have hwo := check_means (hm ▸ href c.message) ho'.outcome
          exact ⟨_, hwo, o', by rw [← hc']; exact ho', by rw [← hc']; exact hwo, rfl⟩)
        (f := fun _ => .value v) (g := fun _ => some (.value v'))
        (fun _ _ _ _ _ => ⟨_, rfl, .value hvw⟩)
      rw [List.map_snd_zip (by omega)] at h1
      rw [List.map_fst_zip (by omega)] at h2
      have hqne : q.predicates ≠ [] := by
        intro hnil
        rw [hnil] at hplen
        exact hne (List.length_eq_zero_iff.mp hplen)
      exact ⟨o, _, .refined hp.ofP hp.atP hgives hqne (.mk h1 hst), by rw [ha]; exact ho,
        by rw [hr]; exact forall_append hrs h2⟩

/-! ## The rule of every site -/

theorem Here.found (H : Here p limits request answer P σ e reads node frame) {s : Meaning.Site}
    (hs : WrittenSite p request answer.frames.val e.place s) :
    Found p request answer P σ e reads s := by
  have hrule := H.rule
  cases hs with
  | parameter hi hd hx hpl =>
    obtain ⟨_, u, D, q, d, rfl, hp⟩ := placed H.isAnswer H.program H.data hi hd hx
    exact H.foundParameter hp hpl
  | given hi hd hx hpl =>
    obtain ⟨_, u, D, q, d, rfl, hp⟩ := placed H.isAnswer H.program H.data hi hd hx
    exact H.foundGiven hp hpl
  | term hn hnot hΦ ht =>
    have hat : ∀ {node'}, p.terms.val[e.place.term.val]? = some node' → node' = node :=
      fun hn' => Option.some.inj (hn'.symm.trans H.atTerm)
    rw [hat hn] at hnot
    cases ht with
    | boolean hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .boolean (by rw [hrule.1]; exact .value .boolean)
    | number hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .number (by rw [hrule.1]; exact .value .number)
    | ratio hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .ratio (by rw [hrule.1]; exact .value .ratio)
    | text hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .text (by rw [hrule.1]; exact .value .text)
    | date hn' hterm =>
      rw [hat hn'] at hterm
      have hty := H.typed
      rw [hterm] at hrule
      simp only [Typed, hterm] at hty
      refine found_nothing hrule.2 .date ?_
      rw [hrule.1, ← H.data.1, offset_means, ← placed_date_means]
      exact .value
        (.date (placedDate_valid hty.2 (offset_valid H.isAnswer.instant_valid)))
    | time hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      refine found_nothing hrule.2 .time ?_
      rw [hrule.1, ← H.data.1, offset_means, ← placed_time_means]
      exact .value .time
    | instant hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      refine found_nothing hrule.2 .instant ?_
      rw [hrule.1, ← H.data.1]
      exact .value (.date H.isAnswer.instant_valid)
    | veto hn' hterm =>
      rw [hat hn'] at hterm
      rw [hterm] at hrule
      exact found_nothing hrule.2 .veto (by rw [hrule.1]; exact .veto .program)
    | own hn' hterm =>
      rw [hat hn'] at hterm
      exact absurd hterm (hnot _)
    | parameter hn' hterm hl => exact H.foundRead hΦ (by rw [← hat hn']; exact hterm) hl
    | result hn' hterm hl => exact H.foundResult hΦ (by rw [← hat hn']; exact hterm) hl
    | binder hn' hterm => exact H.foundBinder hΦ (by rw [← hat hn']; exact hterm)
    | primitive hn' hterm hlen hw =>
      exact H.foundPrimitive hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | junction hn' hterm hlen hw =>
      exact H.foundJunction hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | choose hn' hterm hdw hlen hc hb =>
      exact H.foundChoose hΦ (by rw [← hat hn']; exact hterm) hdw hlen hc hb
    | isVeto hn' hterm hw => exact H.foundProbe hΦ (by rw [← hat hn']; exact hterm) hw
    | self hn' hterm => exact H.foundSelf hΦ (by rw [← hat hn']; exact hterm)
    | project hn' hterm hw => exact H.foundProject hΦ (by rw [← hat hn']; exact hterm) hw
    | list hn' hterm hlen hw => exact H.foundList hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | each hn' hterm hop hwl hwb =>
      exact H.foundEach hΦ (by rw [← hat hn']; exact hterm) hop hwl hwb
    | end' hn' hterm hw => exact H.foundEnd hΦ (by rw [← hat hn']; exact hterm) hw
    | quantity hn' hterm hown => exact H.foundQuantity (by rw [← hat hn']; exact hterm) hown
    | owned hn' hterm hown hw => exact H.foundOwned hΦ (by rw [← hat hn']; exact hterm) hown hw
    | magnitude hn' hterm hw => exact H.foundMagnitude hΦ (by rw [← hat hn']; exact hterm) hw
    | keep hn' hterm hlen hw => exact H.foundKeep hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | fresh hn' hterm hlen hw => exact H.foundFresh hΦ (by rw [← hat hn']; exact hterm) hlen hw
    | freshOwned hn' hterm hlen hwa hw =>
      exact H.foundFreshOwned hΦ (by rw [← hat hn']; exact hterm) hlen hwa hw
    | total hn' hterm hop hwl hwb =>
      rename_i each F t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      exact H.foundTotal hΦ (by rw [← hat hn']; exact hterm) hwl hwb
    | totalOwned hn' hterm hop hwa hwl hwb =>
      rename_i each F a' t' t b
      obtain ⟨operator, elist, ebody, escope⟩ := each
      simp only at hop
      subst hop
      exact H.foundTotalOwned hΦ (by rw [← hat hn']; exact hterm) hwa hwl hwb
    | implicit hn' hterm => exact H.foundImplicit hΦ (by rw [← hat hn']; exact hterm)
    | apply hn' hterm hlen h1 h2 hl hlen' h3 h4 =>
      exact H.foundApply hΦ (by rw [← hat hn']; exact hterm)
        (.apply hn' hterm hlen h1 h2 hl hlen' h3 h4)

/-- Every entry at a place that is written has the rule of its site, with what it reads. -/
theorem entry_found (h : AnswerOf p limits request answer) (hP : WrittenProgram p P)
    (hσ : WrittenRequest p request σ) : ∀ (i : Nat) (e : Entry), answer.entries.val[i]? = some e →
    ∃ reads, readPlaces answer.entries.val e.reads.val = reads.map some ∧
      ∀ s, WrittenSite p request answer.frames.val e.place s →
        Found p request answer P σ e reads s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    obtain ⟨node, frame, hn, hframe, hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e hmem
    rw [← Provenance.analysisAt_entry h.isAnswer.once hmem] at hrule
    refine ⟨reads, hreads, fun s hs => Here.found (limits := limits) (node := node)
      (frame := frame) ⟨h, hP, hσ, hmem, hn, hframe, hscope, hrule, ?_, ?_⟩ hs⟩
    · intro q hq
      obtain ⟨j, e', -, he', hp⟩ := read_entry h.isAnswer he hreads hq
      exact ⟨e', List.mem_of_getElem? he', hp⟩
    · intro q s hq hs
      obtain ⟨j, e', hj, he', rfl⟩ := read_entry h.isAnswer he hreads hq
      obtain ⟨reads', -, hfound⟩ := ih j hj e' he'
      obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
      refine ⟨a, h2, .mk h1 fun r hr => ?_⟩
      obtain ⟨_, _, hread⟩ := forall_mem h3 r hr
      exact hread.derived

end Entries

/-! ## The link -/

/-- Every entry of an answer has the outcome of its site, and reads what that reads. -/
theorem analyses_mean : AnalysesMean := by
  intro p limits request answer P σ hobtained hP hσ e he s hs
  obtain ⟨outlets, h⟩ := Theorems.obtained hobtained
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨reads, hreads, hfound⟩ := entry_found h hP hσ i e hi
  obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
  have honce := h.isAnswer.once
  rw [Provenance.analysisAt_entry honce he] at h2
  refine ⟨a, rs, ⟨h1, fun r hr => ?_⟩, h2, ?_⟩
  · obtain ⟨_, _, hread⟩ := forall_mem h3 r hr
    exact hread.derived
  · have hlen : e.reads.val.length = reads.length := by
      have := congrArg List.length hreads
      simpa [readPlaces] using this
    refine forall_of_get (hlen.trans h3.length_eq) fun n r x hr hx => ?_
    have hnl := (List.getElem?_eq_some_iff.mp hr).1
    have hq := List.getElem?_eq_getElem (l := reads) (i := n) (by omega)
    have hread := get_of_forall h3 hq hx
    have hboth := congrArg (fun l => l[n]?) hreads
    simp only [readPlaces, List.getElem?_map, hr, hq, Option.map_some, Option.some.injEq] at hboth
    obtain ⟨e', he', hpl⟩ := Option.map_eq_some_iff.mp hboth
    have hsite := hread.site
    have hana := hread.outcome
    rw [← hpl] at hsite hana
    rw [Provenance.analysisAt_entry honce (List.mem_of_getElem? he')] at hana
    exact ⟨e', he', hsite, hana⟩

/-- The results of an evaluation have the outcomes of the results of the root. -/
theorem results_mean : ResultsMean := by
  intro p rk limits plan sent request answer P σ D h hi ha hP hσ hD
  have hA := eval_answer h hi ha
  obtain ⟨frame, dn, d, hii⟩ := instance_is hA (φ := 2#usize) .root
  have hidx : dn = p.root := by
    have := hii.index
    exact (UScalar.eq_of_val_eq this).symm
  subst hidx
  obtain ⟨hlen, hout⟩ := hA.isAnswer.outlets d hii.isOf
  obtain ⟨D', hDn, hwd⟩ := written_definition hP hii.isOf
  rw [hP.root, hD] at hDn
  obtain rfl := Option.some.inj hDn
  refine forall_of_get (hlen.trans hwd.results.length_eq) fun r n q hn hq => ?_
  have hrl := (List.getElem?_eq_some_iff.mp hn).1
  have ho := List.getElem?_eq_getElem (l := d.outlets.val) (i := r) (by omega)
  obtain ⟨n', hn', hpl⟩ := hout r _ ho
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨e, he, hpe⟩ := Option.map_eq_some_iff.mp hpl
  obtain ⟨-, hw⟩ := get_of_forall hwd.results ho hq
  have hmem := List.mem_of_getElem? he
  -- the result, read as any other place
  have hΦ := instance_frame .root hii
  have hwt : WrittenTerm p (countAt p answer.frames.val 2#usize) (d.outlets.val[r]).body
      q.body := by
    rw [countAt_of hii.atFrame]
    exact hw
  obtain ⟨b, hb⟩ : ∃ b, IsRead p request answer.frames.val P σ (analysisAt answer.entries.val)
      ⟨2#usize, (d.outlets.val[r]).body⟩ (.term (Meaning.Instance.root p.root.val).frame q.body)
      b := by
    refine read_term hA hP ⟨e, hmem, hpe⟩ (fun s hs => ?_) hΦ hwt
    obtain ⟨reads, -, hfound⟩ := entry_found hA hP hσ n.val e he
    rw [← hpe] at hs ⊢
    obtain ⟨a, rs, h1, h2, h3⟩ := hfound s hs
    refine ⟨a, h2, .mk h1 fun x hx => ?_⟩
    obtain ⟨_, _, hread⟩ := forall_mem h3 x hx
    exact hread.derived
  have hana := hb.outcome
  rw [← hpe, Provenance.analysisAt_entry hA.isAnswer.once hmem] at hana
  exact ⟨e, b, he, by rw [← hP.root]; exact hb.derived, hana⟩

end Lemma.Proofs
