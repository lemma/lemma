import LemmaVerified.Required

/-! The open and asked keys of `CORE.md` 10.2: the asked keys and the keys of a veto for missing
data are open, a value asks for nothing, and every open key is of a required parameter that nothing
binds and the request does not provide. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Rules

/-! ## Analyses -/

/-- 10.2: an analysis whose open keys are of `S`: what it asks for is open, a value asks for
nothing, and the keys of a veto for missing data are open. -/
structure Keyed (S : Set Place) (a : Reading) : Prop where
  asked : a.askedKeys ⊆ a.openKeys
  value : ∀ v, a.outcome = .value v → a.askedKeys = ∅
  missing : ∀ K, a.outcome = .veto (.missing K) → K ⊆ a.openKeys
  within : a.openKeys ⊆ S

/-- The outcome names no missing key. -/
def Unnamed (o : Out) : Prop := ∀ K, o = .veto (.missing K) → K = ∅

theorem Unnamed.value {v : Val} : Unnamed (.value v) := nofun

theorem Unnamed.says {ms : List Message} {o : Out} (h : Provenance.Says ms o) : Unnamed o := by
  intro K hK
  rcases h _ hK with h | ⟨m, -, h⟩
  · exact Why.missing.inj h
  · simp at h

theorem Unnamed.tells {ms : List Message} {o : Out} (h : Provenance.Tells ms o) : Unnamed o := by
  intro K hK
  obtain ⟨m, -, h⟩ := h _ hK
  simp at h

theorem applyBases_unnamed {op : Operator} {vs : List Val} : Unnamed (applyBases op vs) :=
  .says Provenance.applyBases_says

theorem applySized_unnamed {op : Operator} {sizing : Sizing} {owner : Option Usize}
    {vs : List Val} : Unnamed (applySized op sizing owner vs) := by
  intro K hK
  rcases Provenance.applySized_veto hK with h | h
  · exact Why.missing.inj h
  · exact applyBases_unnamed K h

theorem sumOut_unnamed {total : Total} {owner : Option Usize} {vs : List Val} :
    Unnamed (sumOut total owner vs) := .says Provenance.sumOut_says

theorem sortOut_unnamed {descending : Bool} {es : List Thunk} {vs : List Val} :
    Unnamed (sortOut descending es vs) := by
  unfold sortOut
  split_ifs
  · exact nofun
  · exact .value

theorem productOut_unnamed {kind : Amount} {vs : List Val} :
    Unnamed (if vs = [] then .veto (.computation .ListEmpty)
      else foldOut .Multiply (amount kind 1) vs) := by
  split_ifs
  · exact nofun
  · exact .says Provenance.foldOut_says

theorem givenOut_unnamed {reader : Reader} {g : Given} : Unnamed (givenOut reader g) := by
  cases g with
  | Rows rows =>
    intro K hK
    simpa [givenOut] using hK.symm
  | Item i => exact .tells (Provenance.givenOut_tells (by simp))
  | List is => exact .tells (Provenance.givenOut_tells (by simp))

section

variable {S T : Set Place} {a b c d : Reading}

theorem Keyed.mono (h : Keyed S a) (hs : S ⊆ T) : Keyed T a :=
  ⟨h.asked, h.value, h.missing, h.within.trans hs⟩

theorem Keyed.askOrOpen (h : Keyed S a) : a.askOrOpen ⊆ a.openKeys := by
  unfold Reading.askOrOpen
  split
  · exact subset_rfl
  · exact h.asked

theorem Keyed.missing_keys (h : Keyed S a) : a.missing ⊆ a.openKeys := by
  unfold Reading.missing
  split
  · next K hK => exact h.missing K hK
  · exact Set.empty_subset _

theorem Keyed.analysis {o : Out} {K A : Set Place} (hA : A ⊆ K) (hK : K ⊆ S)
    (hm : ∀ M, o = .veto (.missing M) → M ⊆ K) : Keyed S (analysis o K A) := by
  cases o with
  | value v => exact ⟨Set.empty_subset _, fun _ _ => rfl, nofun, hK⟩
  | veto r => exact ⟨hA, nofun, hm, hK⟩

theorem Keyed.constant {o : Out} (h : Unnamed o) : Keyed S (constant o) :=
  ⟨subset_rfl, fun _ _ => rfl, fun K hK => by rw [h K hK]; exact Set.empty_subset _,
    Set.empty_subset _⟩

theorem Keyed.settledValue {v : Val} : Keyed S (settledValue v) := .constant .value

theorem Keyed.fixed {r : Why} (h : ∀ K, r = .missing K → K = ∅) : Keyed S (fixed r) :=
  .constant fun K hK => h K (Out.veto.inj hK)

theorem Keyed.veto {k : VetoKind} {m : Usize} : Keyed S (Rules.veto k m) := by
  cases k <;> exact .fixed nofun

/-- The analysis of a key that the request does not provide. -/
theorem Keyed.site {k : Place} (h : k ∈ S) : Keyed S ⟨.veto (.missing {k}), {k}, {k}⟩ := by
  refine ⟨subset_rfl, nofun, ?_, Set.singleton_subset_iff.mpr h⟩
  rintro K ⟨⟩
  exact subset_rfl

theorem union_subset {l : List Reading} {f : Reading → Set Place} {K : Set Place}
    (h : ∀ a ∈ l, f a ⊆ K) : union (l.map f) ⊆ K := by
  rintro k ⟨s, hs, hk⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact h a ha hk

theorem subset_union {l : List Reading} {f : Reading → Set Place} (h : a ∈ l) :
    f a ⊆ union (l.map f) := fun _ hk => ⟨f a, List.mem_map_of_mem h, hk⟩

theorem Keyed.strict {ops : List Reading} {f : List Val → Out} (hf : ∀ vs, Unnamed (f vs))
    (h : ∀ a ∈ readUntil Reading.Definitive ops, Keyed S a) : Keyed S (strict ops f) := by
  unfold Rules.strict
  refine .analysis ?_ (union_subset fun a ha => (h a ha).within) fun M hM => ?_
  · split_ifs
    · exact Set.empty_subset _
    · exact union_subset fun a ha => (h a ha).askOrOpen.trans (subset_union ha)
  · unfold strictOut at hM
    split at hM
    · next r hr =>
      obtain ⟨a, -, hra⟩ := List.mem_filterMap.mp (List.mem_of_head? hr)
      rw [Out.veto.inj hM] at hra
      exact (Provenance.hard_eq.mp hra).2.elim
    · split_ifs at hM
      · obtain rfl := Why.missing.inj (Out.veto.inj hM)
        exact union_subset fun a ha => (h a ha).missing_keys.trans (subset_union ha)
      · rw [hf _ _ hM]
        exact Set.empty_subset _

theorem Keyed.junction {β : Bool} {ops : List Reading}
    (h : ∀ a ∈ readUntil (Reading.Decides β) ops, Keyed S a) : Keyed S (junction β ops) := by
  unfold Rules.junction
  dsimp only
  split_ifs
  · exact .settledValue
  · refine .analysis subset_rfl (union_subset fun a ha => (h a ha).within) fun M hM => ?_
    unfold junctionOut at hM
    split_ifs at hM
    split at hM
    · next r hr =>
      obtain ⟨a, ha, hra⟩ := List.mem_filterMap.mp (List.mem_of_head? hr)
      refine .trans ((h a ha).missing M ?_) (subset_union ha)
      unfold Reading.why? at hra
      split at hra
      · simp at hra
      · next hv => rw [hv, Option.some.inj hra]; exact hM
    · simp at hM

theorem Keyed.branch (hc : Keyed S c) (hb : Lemma.Stability.ReadsBody c → Keyed S b)
    (hd : Lemma.Stability.ReadsRest c → Keyed S d) : Keyed S (branch c b d) := by
  by_cases hk : c.Settled
  · rcases Lemma.Stability.branch_cases c.outcome with ho | ⟨v, ho, hv⟩ | ⟨r, ho⟩
    · rw [Lemma.Stability.branch_true hk ho]
      exact hb fun _ => ho
    · rw [Lemma.Stability.branch_rest hk ho hv]
      exact hd fun _ => ⟨v, ho, hv⟩
    · rw [Lemma.Stability.branch_veto hk ho]
      refine .fixed fun K hK => Set.subset_empty_iff.mp ?_
      have hm := hc.missing K (hK ▸ ho)
      rwa [show c.openKeys = ∅ from hk] at hm
  · have hb := hb fun h => absurd h hk
    have hd := hd fun h => absurd h hk
    have hbK : b.openKeys ⊆ c.openKeys ∪ b.openKeys ∪ d.openKeys :=
      Set.subset_union_right.trans Set.subset_union_left
    have hdK : d.openKeys ⊆ c.openKeys ∪ b.openKeys ∪ d.openKeys := Set.subset_union_right
    have hcK : c.openKeys ⊆ c.openKeys ∪ b.openKeys ∪ d.openKeys :=
      Set.subset_union_left.trans Set.subset_union_left
    unfold Rules.branch
    rw [ite_eq_right hk]
    refine .analysis ?_ (Set.union_subset (Set.union_subset hc.within hb.within) hd.within)
      fun M hM => ?_
    · split_ifs
      all_goals simp only [Set.union_subset_iff, Set.empty_subset, and_true]
      all_goals first
        | exact ⟨⟨hcK, hb.asked.trans hbK⟩, hd.asked.trans hdK⟩
        | exact ⟨hcK, hb.asked.trans hbK⟩
        | exact ⟨hcK, hd.asked.trans hdK⟩
        | exact hcK
    · split at hM
      · exact (hb.missing M hM).trans hbK
      · exact (hd.missing M hM).trans hdK
      · next ho => exact (hc.missing M (ho.trans hM)).trans hcK

theorem Keyed.probe (h : Keyed S a) : Keyed S (probe a) :=
  ⟨Set.empty_subset _, fun _ _ => rfl, nofun, h.within⟩

theorem Keyed.dependent (ha : Keyed S a) (hb : Keyed S b) : Keyed S (dependent a b) :=
  .analysis (Set.union_subset_union_right _ hb.asked) (Set.union_subset ha.within hb.within)
    fun M hM => (hb.missing M hM).trans Set.subset_union_right

/-- The check of a predicate, whose refusal is no missing data. -/
theorem Keyed.check {place : Place} {w : Bool} {m : Usize} (h : Keyed S a) :
    Keyed S (check (refusal place w m) a) := by
  unfold Rules.check
  split_ifs
  · refine ⟨subset_rfl, nofun, fun K hK => ?_, h.within⟩
    unfold refusal at hK
    split_ifs at hK <;> simp at hK
  · exact h

end

/-! ## The rules -/

section

variable {p : Program} {request : Request} {frames : List Frame} {α : Analyses} {place : Place}
  {a : Reading} {reads : List (Place × Bool)} {S : Set Place}

/-- What is read has analyses whose open keys are of `S`. -/
def ReadsKeyed (S : Set Place) (α : Analyses) (reads : List (Place × Bool)) : Prop :=
  ∀ r ∈ reads, Keyed S (α r.1)

theorem ReadsKeyed.head {q : Place} {w : Bool} (h : ReadsKeyed S α ((q, w) :: reads)) :
    Keyed S (α q) := h _ List.mem_cons_self

theorem ReadsKeyed.tail {r : Place × Bool} (h : ReadsKeyed S α (r :: reads)) :
    ReadsKeyed S α reads := fun _ hr => h _ (List.mem_cons_of_mem _ hr)

/-- An operand that a walk reads is read. -/
theorem walk_read {β : Type} {g : β → Reading} {stops ends : Reading → Prop} {items : List β}
    (ha : a ∈ readUntil stops (items.map g)) :
    ∃ x w, (x, w) ∈ items.zip (demandUntil ends (readUntil stops (items.map g))) ∧ g x = a := by
  generalize hb : demandUntil ends (readUntil stops (items.map g)) = bs
  have hlen : bs.length = (readUntil stops (items.map g)).length := by
    rw [← hb, demandUntil_length]
  clear hb
  induction items generalizing bs with
  | nil => simp [readUntil] at ha
  | cons x items ih =>
    simp only [List.map_cons, readUntil] at ha hlen
    cases bs with
    | nil => split_ifs at hlen
    | cons w bs =>
      split_ifs at ha hlen with hs
      · exact ⟨x, w, by simp, (List.mem_singleton.mp ha).symm⟩
      · rcases List.mem_cons.mp ha with ha | ha
        · exact ⟨x, w, by simp, ha.symm⟩
        · obtain ⟨y, v, hy, hya⟩ := ih ha bs (by simpa using hlen)
          exact ⟨y, v, List.mem_cons_of_mem _ hy, hya⟩

theorem walk_keyed {stops ends : Reading → Prop} {ps : List Place}
    (h : ReadsKeyed S α (walkReads α stops ends ps)) :
    ∀ a ∈ readUntil stops (ps.map α), Keyed S a := by
  intro a ha
  obtain ⟨q, w, hq, rfl⟩ := walk_read (ends := ends) ha
  exact h _ hq

theorem places_keyed {ps : List Place} {f : List Val → Out} (hf : ∀ vs, Unnamed (f vs))
    (h : ReadsKeyed S α (primitiveReads α ps)) : Keyed S (strict (ps.map α) f) :=
  .strict hf (walk_keyed h)

theorem junctionOf_keyed {β : Bool} {ps : List Place}
    (h : ReadsKeyed S α (junctionReads α β ps)) : Keyed S (junctionOf α β ps) :=
  .junction (walk_keyed h)

theorem choose_keyed {cs : List (Place × Place)} {d : Option Place} {w : Bool}
    (h : ReadsKeyed S α (chooseReads α cs d w)) : Keyed S (choose α cs d) := by
  induction cs generalizing w with
  | nil =>
    cases d with
    | none => exact .fixed nofun
    | some q => exact h.head
  | cons x cs ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨v, v', hc, hb, hr⟩ := Lemma.Stability.chooseReads_cons (α := α) c b cs d w
    exact .branch (h _ (hc List.mem_cons_self)) (fun hk => h _ (hb hk))
      fun hk => ih fun r hm => h r (hr hk hm)

theorem headed_keyed {head : Place} {rest : Reading × List (Place × Bool)}
    (he : (a, reads) = headed α head rest) (h : ReadsKeyed S α reads)
    (hr : ReadsKeyed S α rest.2 → Keyed S rest.1) : Keyed S a := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact .dependent h.head (hr h.tail)

theorem scaled_keyed {d family owner : Usize} {units : List Usize} {f : (Usize → ℚ) → Out}
    (hf : ∀ scale, Unnamed (f scale))
    (h : ReadsKeyed S α (scaled p α d family units owner f).2) :
    Keyed S (scaled p α d family units owner f).1 := places_keyed (fun _ => hf _) h

theorem inUnit_unnamed {family : Usize} {owner : Option Usize} {n scale : ℚ} :
    Unnamed (inUnit family owner n scale) := .tells Provenance.inUnit_tells

theorem magnitudeIn_unnamed {q scale : ℚ} : Unnamed (magnitudeIn q scale) :=
  .tells Provenance.magnitudeIn_tells

theorem follows_keyed {q : Place} (hr : Follows α q a reads) (h : ReadsKeyed S α reads) :
    Keyed S a := by
  obtain ⟨rfl, rfl⟩ := hr
  exact h.head

theorem force_keyed {t : Thunk} (h : ReadsKeyed S α (force α t).2) : Keyed S (force α t).1 := by
  cases t with
  | ready v => exact .settledValue
  | place q => exact h.head

theorem quantity_keyed {q : Quantity} (hr : QuantityRule p frames α place q a reads)
    (h : ReadsKeyed S α reads) : Keyed S a := by
  unfold QuantityRule at hr
  split at hr
  · rw [hr.1]; exact .constant inUnit_unnamed
  · dsimp only at hr
    split at hr
    · exact follows_keyed hr h
    · obtain ⟨d, -, hr⟩ := hr
      exact headed_keyed hr h (scaled_keyed fun _ => inUnit_unnamed)

theorem magnitude_keyed {m : Magnitude} (hr : MagnitudeRule p frames α place m a reads)
    (h : ReadsKeyed S α reads) : Keyed S a := by
  unfold MagnitudeRule at hr
  dsimp only at hr
  split at hr
  · obtain ⟨d, -, hr⟩ := hr
    exact headed_keyed hr h (scaled_keyed fun _ => magnitudeIn_unnamed)
  · exact headed_keyed hr h fun _ => .constant magnitudeIn_unnamed
  · exact follows_keyed hr h

theorem sized_keyed {op : Operator} {es : List Usize} {sizing : Sizing}
    (hr : SizedRule α place op es sizing a reads) (h : ReadsKeyed S α reads) : Keyed S a := by
  unfold SizedRule at hr
  dsimp only at hr
  split at hr
  · split at hr
    · exact follows_keyed hr h
    · exact headed_keyed hr h (places_keyed fun _ => applySized_unnamed)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    exact places_keyed (fun _ => applySized_unnamed) h

theorem sum_keyed {frame : Usize} {total : Total} {ps : List Place}
    (h : ReadsKeyed S α (sumRule α frame total ps).2) :
    Keyed S (sumRule α frame total ps).1 := by
  unfold sumRule at h ⊢
  dsimp only at h ⊢
  split at h
  · split at h
    · exact h.head
    · exact headed_keyed rfl h (places_keyed fun _ => sumOut_unnamed)
  · exact places_keyed (fun _ => sumOut_unnamed) h

theorem eachOf_keyed {frame : Usize} {op : ListOperator} {es : List Thunk} {ks : List Usize}
    {body : Usize} (h : ReadsKeyed S α (eachOf α frame op es ks body).2) :
    Keyed S (eachOf α frame op es ks body).1 := by
  unfold eachOf at h ⊢
  dsimp only at h ⊢
  split at h
  · exact .settledValue
  · exact places_keyed (fun _ => .value) h
  · exact places_keyed (fun _ => sortOut_unnamed) h
  · exact choose_keyed h
  · exact junctionOf_keyed h
  · exact sum_keyed h
  · exact places_keyed (fun _ => productOut_unnamed) h

theorem each_keyed {each : Each} (hr : EachRule frames α place each a reads)
    (h : ReadsKeyed S α reads) : Keyed S a := by
  unfold EachRule at hr
  dsimp only at hr
  split at hr
  · obtain ⟨ks, -, rfl, rfl⟩ := hr
    exact .dependent h.head (eachOf_keyed h.tail)
  · exact follows_keyed hr h

theorem end_keyed {list : Place} {last : Bool} (hr : EndRule α list last a reads)
    (h : ReadsKeyed S α reads) : Keyed S a := by
  unfold EndRule at hr
  split at hr
  · dsimp only at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine .dependent h.head ?_
    have ht := h.tail
    split at ht
    · exact force_keyed ht
    · exact .fixed nofun
  · exact follows_keyed hr h

theorem raw_keyed {frame : Frame} {parameter : Parameter} {x : Usize}
    (h : ReadsKeyed S α (Rules.raw p request α frame parameter place x).reads) :
    Keyed S (Rules.raw p request α frame parameter place x).reading := by
  unfold Rules.raw at h ⊢
  dsimp only at h ⊢
  split at h
  · exact h.head
  · split at h
    · exact h.head
    · split at h
      · exact h.head
      · exact h.head

theorem parameter_keyed {x : Usize} (hr : ParameterRule p request frames α place x a reads)
    (h : ReadsKeyed S α reads) : Keyed S a := by
  obtain ⟨frame, definition, parameter, -, -, -, hr⟩ := hr
  rcases hr with ⟨-, rfl, rfl⟩ | ⟨v, k, -, -, -, rfl, rfl⟩
  · exact raw_keyed h
  · refine .dependent (raw_keyed fun r hm => h r (List.mem_append_left _ hm))
      (.strict (fun _ => .value) fun b hb => ?_)
    obtain ⟨c, w, hc, rfl⟩ := walk_read (ends := Reading.Hard) hb
    exact .check (h _ (List.mem_append_right _
      (Provenance.mem_zip_map (f := fun c : Predicate => (⟨k, c.condition⟩ : Place)) hc)))

theorem given_keyed {x : Usize} (hr : GivenRule p request frames α place x a reads)
    (h : ReadsKeyed S α reads)
    (hs : ∀ k, Provenance.MissingSite p request frames place a k (.Given x) → k ∈ S) :
    Keyed S a := by
  obtain ⟨frame, definition, parameter, hf, hd, hx, hr⟩ := hr
  split at hr
  · obtain ⟨-, _, _, -, -, rfl⟩ := hr
    exact .settledValue
  · split at hr
    · unfold GivenMeasure at hr
      split at hr
      · rw [hr.1]; exact .constant givenOut_unnamed
      · dsimp only at hr
        split at hr
        · exact follows_keyed hr h
        · obtain ⟨d, -, hr⟩ := hr
          exact headed_keyed hr h (scaled_keyed fun _ => givenOut_unnamed)
    · rw [hr.1]; exact .constant givenOut_unnamed
  · next hv =>
    obtain ⟨-, hr⟩ := hr
    split_ifs at hr with hl
    · have hk := hs _ ⟨x, frame, definition, parameter, rfl, hf, hd, hx, hv, hl, rfl, hr⟩
      rw [hr]
      exact .site hk
    · rw [hr]; exact .settledValue

/-- 10.2, 10.3: what a rule gives has its open keys of those that it reads, and its own when its
place is a missing site. -/
theorem rule_keyed {t : Term} (hr : Rule p request frames α place a reads t)
    (h : ReadsKeyed S α reads)
    (hs : ∀ k, Provenance.MissingSite p request frames place a k t → k ∈ S) : Keyed S a := by
  cases t with
  | Parameter x => exact parameter_keyed hr h
  | Given x => exact given_keyed hr h hs
  | Read l =>
    obtain ⟨_, _, _, -, -, -, hr⟩ := hr
    exact follows_keyed hr h
  | Binder k =>
    obtain ⟨_, _, -, -, hr⟩ := hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    exact force_keyed h
  | Implicit g =>
    obtain ⟨_, _, -, -, hr⟩ := hr
    split at hr
    · exact follows_keyed hr h
    · obtain ⟨_, -, hr⟩ := hr
      exact follows_keyed hr h
  | Project e label ds =>
    simp only [Rule] at hr
    unfold ProjectRule at hr
    split at hr
    · exact follows_keyed hr h
    · obtain ⟨_, _, -, -, rfl, rfl⟩ := hr
      exact .dependent h.head h.tail.head
  | Apply application =>
    obtain ⟨_, _, -, rfl, -⟩ := hr
    exact .settledValue
  | Primitive op es =>
    obtain ⟨rfl, rfl⟩ := hr
    exact places_keyed (fun _ => applyBases_unnamed) h
  | Junction β es =>
    obtain ⟨rfl, rfl⟩ := hr
    exact junctionOf_keyed h
  | Choose d bs =>
    obtain ⟨rfl, rfl⟩ := hr
    exact choose_keyed h
  | Veto k m =>
    obtain ⟨rfl, -⟩ := hr
    exact .veto
  | Probe e =>
    obtain ⟨rfl, rfl⟩ := hr
    exact .probe h.head
  | Each each => exact each_keyed hr h
  | End last list => exact end_keyed hr h
  | Own =>
    obtain ⟨_, -, rfl, -⟩ := hr
    exact .settledValue
  | Quantity q => exact quantity_keyed hr h
  | Magnitude m => exact magnitude_keyed hr h
  | Sized op es sizing => exact sized_keyed hr h
  | _ =>
    obtain ⟨rfl, -⟩ := hr
    exact .settledValue

end

/-! ## Answers -/

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- The open keys of every entry are of a set for its place, when it has the key of a missing site
and the sets of what the entry reads. -/
theorem answer_keyed (h : IsAnswer p request answer) {S : Place → Set Place}
    (hs : ∀ (j : Nat) e k, answer.entries.val[j]? = some e →
      Provenance.IsMissingSite p request answer j k → k ∈ S e.place)
    (hr : ∀ e ∈ answer.entries.val, ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      (∃ frame, answer.frames.val[e.place.frame.val]? = some frame ∧ frame.scope = node.scope) →
      Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
        (reading e.analysis) reads node.term → ∀ r ∈ reads, S r.1 ⊆ S e.place)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) :
    Keyed (S e.place) (reading e.analysis) := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    obtain ⟨node, frame, hn, hf, hscope, reads, hreads, hrule⟩ :=
      h.ruled e (List.mem_of_getElem? he)
    refine rule_keyed hrule (fun r hm => ?_) fun k hk => hs i e k he ⟨e, node, he, hn, hk⟩
    obtain ⟨j, e', hj, he', hp⟩ := Lemma.Stability.read_before h he hreads hm
    rw [← hp, Provenance.analysisAt_entry h.once (List.mem_of_getElem? he')]
    exact (ih j hj he').mono (hp ▸ hr e (List.mem_of_getElem? he) node reads hn
      ⟨frame, hf, hscope⟩ hrule r hm)

/-- 10.2: the analysis of every entry asks for open keys only, and for none when it is a value, and
the keys of its veto for missing data are open. -/
theorem answer_analyzed (h : IsAnswer p request answer) {e : Entry}
    (he : e ∈ answer.entries.val) : Keyed Set.univ (reading e.analysis) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact answer_keyed h (S := fun _ => Set.univ) (fun _ _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ _ _ _ _ _ => subset_rfl) (List.getElem?_eq_getElem hi)

/-- 10.2: the asked keys are open keys. -/
theorem asked_open (h : IsAnswer p request answer) {e : Entry}
    (he : e ∈ answer.entries.val) :
    (reading e.analysis).askedKeys ⊆ (reading e.analysis).openKeys := (answer_analyzed h he).asked

/-- 10.2: a value asks for nothing. -/
theorem value_asks (h : IsAnswer p request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {v : Val} (hv : (reading e.analysis).outcome = .value v) :
    (reading e.analysis).askedKeys = ∅ := (answer_analyzed h he).value v hv

/-- The keys of a veto for missing data are open. -/
theorem missing_open (h : IsAnswer p request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K ⊆ (reading e.analysis).openKeys := (answer_analyzed h he).missing K hK

/-- The key of a missing site, for the place that has it. -/
def SiteKey (p : Program) (request : Request) (answer : Answer) (q k : Place) : Prop :=
  ∃ e ∈ answer.entries.val, ∃ node, e.place = q ∧ p.terms.val[q.term.val]? = some node ∧
    Provenance.MissingSite p request answer.frames.val q (reading e.analysis) k node.term

/-- A place that is not of a request value has no missing key of its own. -/
theorem NotGiven.no_site {q k : Place} (hg : NotGiven p q) : ¬ SiteKey p request answer q k := by
  rintro ⟨e, -, node, -, hn, x, frame, definition, parameter, ht, -⟩
  exact hg node x hn ht

/-- The key of a missing site that an entry reads is of a required parameter. -/
theorem site_required (hp : ∀ site, failing p site = none)
    (hh : HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val)) {e : Entry}
    {node : Node} {f : Frame} {reads : List (Place × Bool)}
    (hn : p.terms.val[e.place.term.val]? = some node)
    (hfm : answer.frames.val[e.place.frame.val]? = some f) (hscope : f.scope = node.scope)
    (hrule : Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
      (reading e.analysis) reads node.term) {r : Place × Bool} (hr : r ∈ reads) {k : Place}
    (hs : SiteKey p request answer r.1 k) : RequiredKey p request answer k := by
  have hg : ¬ NotGiven p r.1 := fun hg => hg.no_site hs
  obtain ⟨-, -, node', -, hn', x, frame, definition, parameter, ht', hf, hdef, hx, hv, hl, rfl,
    -⟩ := hs
  by_cases hpar : ∃ y, node.term = .Parameter y
  · obtain ⟨y, hy⟩ := hpar
    have hrule' := hrule
    rw [hy] at hrule'
    obtain ⟨f₀, D, P, hf₀, hD, hP, harg, hdefault, hplace⟩ := parameter_reads hp hrule' hr hg
    have hframe : r.1.frame = e.place.frame := by rw [hplace]
    have hterm : r.1.term = P.given := by rw [hplace]
    obtain ⟨d, -, hdd⟩ := Lemma.Stability.parameter_site hp hn hfm hscope (.inl hy) hD
    obtain ⟨-, ⟨given, hgiven, -, hgt⟩, -⟩ := parameter_scoped hp hdd hP
    rw [← hterm, hn'] at hgiven
    obtain rfl := Option.some.inj hgiven
    rw [ht'] at hgt
    obtain rfl := Term.Given.inj hgt
    rw [hframe] at hf hdef
    obtain rfl := Option.some.inj (hdef.symm.trans hD)
    obtain rfl := Option.some.inj (hx.symm.trans hP)
    obtain rfl := Option.some.inj (hf.symm.trans hf₀)
    rw [hframe]
    exact ⟨frame, definition, x, parameter, hf, hdef, hx, rfl, hv, harg, hdefault hv, hl⟩
  · exact absurd (rule_noGiven hp hh hn hrule (fun y hy => hpar ⟨y, hy⟩) _ hr) hg

/-- The open keys of an entry are of required parameters, or the key of its own missing site. -/
theorem open_sites (h : IsAnswer p request answer) (hp : ∀ site, failing p site = none)
    (hh : HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val)) {e : Entry}
    (he : e ∈ answer.entries.val) :
    Keyed {k | RequiredKey p request answer k ∨ SiteKey p request answer e.place k}
      (reading e.analysis) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  refine answer_keyed h
    (S := fun q => {k | RequiredKey p request answer k ∨ SiteKey p request answer q k})
    ?_ ?_ (List.getElem?_eq_getElem hi)
  · rintro j e k hj ⟨e', node, hj', hn, hk⟩
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    exact .inr ⟨e, List.mem_of_getElem? hj, node, rfl, hn, hk⟩
  · rintro e he node reads hn ⟨f, hf, hscope⟩ hrule r hr k (hk | hk)
    · exact .inl hk
    · exact .inl (site_required hp hh hn hf hscope hrule hr hk)

/-- 10.2: every open key of a place that is not of a request value is of a required parameter that
nothing binds and the request does not provide. -/
theorem open_required (h : IsAnswer p request answer) (hp : ∀ site, failing p site = none)
    (hh : HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val)) {e : Entry}
    (he : e ∈ answer.entries.val) (hg : NotGiven p e.place) :
    ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k := by
  intro k hk
  rcases (open_sites h hp hh he).within hk with hk | hk
  · exact hk
  · exact absurd hk hg.no_site

/-- The place of a result of the root is not of a request value. -/
theorem outlet_noGiven (h : IsAnswer p request answer) (hp : ∀ site, failing p site = none)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) : NotGiven p e.place := by
  obtain ⟨D, hD, -⟩ := (premises_root hp).2
  obtain ⟨hlen, houts⟩ := h.outlets D hD
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hn
  rw [hlen] at hl
  obtain ⟨n', hn', hplace⟩ := houts l _ (List.getElem?_eq_getElem hl)
  rw [← (List.getElem?_eq_some_iff.mp hn').2, he, Option.map_some, Option.some.injEq] at hplace
  rw [hplace]
  obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition hp hD
  exact scope_noGiven (hos _ (List.getElem_mem hl)) _

/-! ## The answers of `eval` -/

/-- 10.2, for the answers of `eval`: the asked keys are open keys, a value asks for nothing, and the
keys of a veto for missing data are open. -/
theorem EvalAnswer.keys (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) :
    (reading e.analysis).askedKeys ⊆ (reading e.analysis).openKeys ∧
    (∀ v, (reading e.analysis).outcome = .value v → (reading e.analysis).askedKeys = ∅) ∧
    ∀ K, (reading e.analysis).outcome = .veto (.missing K) → K ⊆ (reading e.analysis).openKeys :=
  ⟨asked_open h.isAnswer he, fun _ => value_asks h.isAnswer he, fun _ => missing_open h.isAnswer he⟩

/-- 10.2, for the answers of `eval`: every open key is of a required parameter that nothing binds
and the request does not provide. -/
theorem EvalAnswer.open_required (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) (hg : NotGiven p e.place) :
    ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k :=
  Proofs.open_required h.isAnswer h.premises h.holds he hg

/-- The same, for the results of the root. -/
theorem EvalAnswer.results_open (h : EvalAnswer p limits request answer) {n : Usize}
    (hn : n ∈ answer.outlets.val) {e : Entry} (he : answer.entries.val[n.val]? = some e) :
    ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k :=
  h.open_required (List.mem_of_getElem? he) (outlet_noGiven h.isAnswer h.premises hn he)

end

end Lemma.Proofs
