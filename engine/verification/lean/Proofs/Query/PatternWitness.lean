module
public import Specification.Ir.PatternWitness
public import Proofs.QueryFinitePattern

@[expose] public section

namespace Lemma.Ir.PatternWitness

open QueryFinitePattern

variable {p q k : Key} {c : Ctx} {supplied support paths : List Key}

theorem fresh_unused (covered : ∀ j, c.req j ≠ none → j ∈ supplied)
    (mem : Segment.position (fresh supplied) ∈ k) : c.req k = none := by
  by_contra present
  have inside : fresh supplied ∈ supplied.flatten.map positionIndex :=
    List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨k,covered k present,mem⟩,rfl⟩
  unfold fresh at inside
  cases h : (supplied.flatten.map positionIndex).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at inside; cases inside
  | some i =>
    have bound := (List.max?_eq_some_iff.mp h).2 _ inside
    rw [h] at bound
    exact Nat.not_succ_le_self i bound

theorem fill_matches (p : Key) {index : Nat} (positive : 1 ≤ index) :
    Key.Matches p (fill index p) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    refine List.Forall₂.cons ?_ ih
    change Segment.Matches a (if a = .position 0 then .position index else a)
    split
    · subst a
      exact ⟨index,rfl,positive⟩
    · rename_i h
      cases a with
      | position i =>
        cases i with
        | zero => contradiction
        | succ => rfl
      | label | application => rfl

theorem fill_missing (covered : ∀ j, c.req j ≠ none → j ∈ supplied)
    (matched : Key.Matches p k) (absent : c.req k = none) :
    c.req (fill (fresh supplied) p) = none := by
  by_cases wild : Segment.position 0 ∈ p
  · apply fresh_unused covered
    exact List.mem_map.mpr ⟨_,wild,by simp⟩
  · have same := Key.eq_of_matches wild (fill_matches p (index := fresh supplied)
      (Nat.succ_pos _))
    rwa [same,← Key.eq_of_matches wild matched]

private theorem meet_spec {a b x : Segment} :
    (∃ d, meetSegment a b = some d ∧ Segment.Matches d x) ↔
      Segment.Matches a x ∧ Segment.Matches b x := by
  cases a
  case' position i => cases i
  all_goals
    cases b
    case' position j => cases j
  all_goals simp [meetSegment,Segment.Matches]
  all_goals grind

theorem overlap_spec :
    (∃ d, overlap p q = some d ∧ Key.Matches d k) ↔
      Key.Matches p k ∧ Key.Matches q k := by
  induction p generalizing q k with
  | nil => cases q <;> cases k <;> simp [overlap,Key.Matches]
  | cons a p ih =>
    cases q with
    | nil => cases k <;> simp [overlap,Key.Matches]
    | cons b q =>
      simp only [overlap,bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
      cases k with
      | nil => simp [Key.Matches]
      | cons x k =>
        rw [show Key.Matches (a :: p) (x :: k) ↔ _ from List.forall₂_cons,
          show Key.Matches (b :: q) (x :: k) ↔ _ from List.forall₂_cons,
          and_and_and_comm,← meet_spec]
        unfold Key.Matches at ih
        rw [← ih]
        constructor
        · rintro ⟨_,⟨d,h,e,r,rfl⟩,matched⟩
          obtain ⟨m,n⟩ := List.forall₂_cons.mp matched
          exact ⟨⟨d,h,m⟩,e,r,n⟩
        · rintro ⟨⟨d,h,m⟩,e,r,n⟩
          exact ⟨_,⟨d,h,e,r,rfl⟩,List.Forall₂.cons m n⟩

theorem overlap_refines {d : Key} (eq : overlap p q = some d) :
    Key.Matches d k ↔ Key.Matches p k ∧ Key.Matches q k := by
  rw [← overlap_spec,eq]
  simp

/-- Adding a support path only requires refining representatives that
intersect it. Other keys keep their previous representative. -/
theorem closure_represents (p : Key) (support : List Key) :
    Represents p support (closure p support) := by
  induction support using List.reverseRecOn with
  | nil => simp [Represents,closure]
  | append_singleton ps a ih =>
    have step : closure p (ps ++ [a]) =
        (closure p ps ++ (closure p ps).filterMap (overlap a)).dedup := by
      simp [closure,List.foldl_append]
    rw [step]
    simp only [Represents,List.mem_dedup,List.mem_append,List.mem_filterMap,List.mem_singleton]
    constructor
    · rintro q (mem | ⟨b,mem,eq⟩) k matched
      · exact ih.1 q mem k matched
      · exact ih.1 b mem k ((overlap_refines eq).mp matched).2
    · intro k matched
      obtain ⟨b,mem,hit,all⟩ := ih.2 k matched
      by_cases ha : Key.Matches a k
      · obtain ⟨d,eq,hd⟩ := overlap_spec.mpr ⟨ha,hit⟩
        refine ⟨d,.inr ⟨b,mem,eq⟩,hd,?_⟩
        rintro q (hq | rfl) h j hj
        · exact all q hq h j ((overlap_refines eq).mp hj).2
        · exact ((overlap_refines eq).mp hj).1
      · refine ⟨b,.inl mem,hit,?_⟩
        rintro q (hq | rfl) h
        · exact all q hq h
        · exact absurd h ha

theorem closed_mem (h : closed support = true) (hp : p ∈ support) (hq : q ∈ support)
    {d : Key} (eq : overlap p q = some d) : d ∈ support := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  simpa [eq] using check

private theorem combine (h : closed support = true) (matched : Key.Matches q k)
    (mem : q ∈ support) (rest : List Key) (sub : rest ⊆ support) :
    ∃ b ∈ support, Key.Matches b k ∧ (∀ j, Key.Matches b j → Key.Matches q j) ∧
      ∀ a ∈ rest, Key.Matches a k → ∀ j, Key.Matches b j → Key.Matches a j := by
  induction rest using List.reverseRecOn with
  | nil => exact ⟨q,mem,matched,fun _ => id,by simp⟩
  | append_singleton ps a ih =>
    obtain ⟨b,hb,hit,keep,all⟩ := ih (fun _ m => sub (List.mem_append_left _ m))
    simp only [List.mem_append,List.mem_singleton]
    by_cases ha : Key.Matches a k
    · obtain ⟨d,eq,hd⟩ := overlap_spec.mpr ⟨ha,hit⟩
      refine ⟨d,closed_mem h (sub (by simp)) hb eq,hd,
        fun j hj => keep j ((overlap_refines eq).mp hj).2,?_⟩
      rintro x (hx | rfl) hxk j hj
      · exact all x hx hxk j ((overlap_refines eq).mp hj).2
      · exact ((overlap_refines eq).mp hj).1
    · refine ⟨b,hb,hit,keep,?_⟩
      rintro x (hx | rfl) hxk
      · exact all x hx hxk
      · exact absurd hxk ha

theorem samples_represent (p : Key) (support : List Key) :
    Represents p support (samples support p) := by
  unfold samples
  split
  case isFalse => exact closure_represents p support
  rename_i h
  constructor
  · intro d hd k hit
    rcases List.mem_cons.mp hd with rfl | mem
    · exact hit
    obtain ⟨q,_,eq⟩ := List.mem_filterMap.mp mem
    exact ((overlap_refines eq).mp hit).1
  · intro k hit
    by_cases someMatch : ∃ q ∈ support, Key.Matches q k
    · obtain ⟨q,mem,matched⟩ := someMatch
      obtain ⟨b,hb,good,_,all⟩ := combine h matched mem support (fun _ m => m)
      obtain ⟨d,eq,hd⟩ := overlap_spec.mpr ⟨hit,good⟩
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨b,hb,eq⟩),hd,
        fun a ha hak j hj => all a ha hak j ((overlap_refines eq).mp hj).2⟩
    · exact ⟨p,List.mem_cons_self,hit,fun a ha hak => (someMatch ⟨a,ha,hak⟩).elim⟩

theorem closed_count (h : closed support = true) (p : Key) :
    (samples support p).length ≤ support.length + 1 := by
  simp only [samples,h,↓reduceIte,List.length_cons]
  exact Nat.succ_le_succ (List.length_filterMap_le _ _)

theorem representatives_spec (p : Key) (support : List Key) :
    Represents p support (representatives support p) := by
  unfold representatives
  split
  case isFalse => exact samples_represent p support
  rename_i h
  refine ⟨?_,?_⟩
  · intro q mem
    rw [List.mem_singleton.mp mem]
    exact fun _ => id
  intro k hit
  refine ⟨p,List.mem_singleton_self _,hit,?_⟩
  intro a ha hak j hj
  obtain ⟨d,eq,_⟩ := overlap_spec.mpr ⟨hit,hak⟩
  have same : d = p := by simpa [eq] using List.all_eq_true.mp h a ha
  subst d
  exact ((overlap_refines eq).mp hj).2

theorem representative_count (h : closed support = true) (p : Key) :
    (representatives support p).length ≤ support.length + 1 := by
  unfold representatives
  split
  · simp
  · exact closed_count h p

end Lemma.Ir.PatternWitness
