module
public import Proofs.QueryGraphPaths

/-! Compact semantic graphs. Select words from the program catalogue and,
for Known only, literal input paths. An open amount can change its row
positions freely. A supplied amount can force arbitrary individual positions. -/

@[expose] public section

namespace Lemma.Ir.PatternGraph

open Classical QueryFinitePattern QueryFiniteNeeded QueryDepthW.Rank Closure

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {k : Key} {ks : Finset Key}

def Covered (s : Finset Key) (Q : Key → Prop) : Prop :=
  ∀ k, Q k → ∃ p ∈ s, Key.Matches p k ∧ ∀ x, Key.Matches p x → Q x

theorem needed_covered (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : Covered (catalogue c.prog A) (Needed c A L e.place) := by
  rintro k ⟨Φ, l, hp, arg, hm, req⟩
  have reached := finP_pending_reaches hp
  refine ⟨Φ.keyOf l, given_mem hs ht he reached, hm, fun x hx => ⟨Φ, l, hp, arg, hx, ?_⟩⟩
  by_cases zero : Segment.position 0 ∈ Φ.instance.path
  · exact finP_unsupplied hs.intake (finN_reaches ht he reached).instance'.holds zero hx
  · have lit := finN_keyOf_no_zero (l := l) zero
    rwa [Key.eq_of_matches lit hx, ← Key.eq_of_matches lit hm]

/-- At an open member the positions of every row key can be forgotten. -/
theorem open_row (hs : Setup c A L) {d l : Nat} {T : Ty} {v : ReqVal}
    (shape : Shape c d l T v) (row : v.RowKey k) (depth : Key.rows k ≤ L.rows) :
    finPZero k ∈ catalogue c.prog A ∧
    ∀ x, Key.Matches (finPZero k) x →
      ∃ v', Shape c d l T v' ∧ v'.RowKey x ∧ Key.rows x ≤ L.rows := by
  obtain ⟨siteKey, dd, q, label, site, pre, eq, clean⟩ := finP_rowKey_prefix shape row
  have limit := depth.trans (rows_of_rowKey hs shape row)
  constructor
  · obtain ⟨-, lens, parts⟩ :=
      finP_site_len hs.planned.haccepted.hshaped hs.planned.haccepted.hscope hs.ann site
    apply mem_catalogue.mpr
    constructor
    · intro s mem
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
      rcases parts t (pre.subset ht) with ⟨l', hl, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨j, rfl⟩
      · simp [alphabet, finPZ, hl]
      · simp [alphabet, finPZ, hn]
      · exact position_mem (Nat.zero_le _)
    · have := lens k pre
      have := Nat.mul_le_mul_right (c.prog.definitions.length + 2) limit
      simp only [finPZero, List.length_map, memberLength, siteLength]
      omega
  · intro x hx
    have same := (finP_matches hx).1
    rw [finP_zero_zero] at same
    have dep : Key.rows x ≤ L.rows := by rw [← finP_rows_zero, same, finP_rows_zero]; exact depth
    rw [eq, finP_zero_append] at hx
    obtain ⟨q', y, rfl, matchQ, last⟩ := RKP.matches_snoc (p := finPZero q) (s := .label label) hx
    obtain rfl : Segment.label label = y := last
    obtain ⟨sameQ, cleanQ⟩ := finP_matches matchQ
    rw [finP_zero_zero] at sameQ
    obtain ⟨v', ok, named⟩ := finP_rowKey_move sameQ.symm
      (fun h => clean (by rw [eq]; exact List.mem_append_left _ h)) cleanQ row eq shape
    exact ⟨v', ok, named, dep⟩

theorem reach_covered (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (paths : ∀ k, k ∈ ks ↔ c.SuppliedPath L k) :
    Covered (catalogue c.prog A ∪ ks) (Reach c A L e.place) := by
  rintro k ⟨ρ, p, reach, consulted, hm⟩
  obtain ⟨Φ, l, fb, rfl, -⟩ := id consulted
  obtain ⟨arg, own | supplied | future⟩ := (consults_split hs).mp consulted
  · subst p
    exact ⟨_, Finset.mem_union_left _ (given_mem hs ht he reach), hm,
      fun _ h => ⟨_, _, reach, consulted, h⟩⟩
  · obtain ⟨K, v, D, m, -, req, -, -, shape, row, depth⟩ := supplied
    exact ⟨p, Finset.mem_union_right _ ((paths p).mpr (.inr ⟨K, v, req, row, depth⟩)),
      hm, fun _ h => ⟨_, _, reach, consulted, h⟩⟩
  · obtain ⟨sup, D, m, v, hd, member, shape, row, depth⟩ := future
    have lit := no_zero_rowKey shape row
    obtain rfl := Key.eq_of_matches lit hm
    obtain ⟨mem, move⟩ := open_row hs shape row depth
    refine ⟨_, Finset.mem_union_left _ mem, finP_matches_zero lit, ?_⟩
    intro x hx
    obtain ⟨v', ok, named, dep⟩ := move x hx
    exact ⟨_, x, reach, (consults_split hs).mpr
      ⟨arg, .inr (.inr ⟨sup, D, m, v', hd, member, ok, named, dep⟩)⟩,
      finP_matches_self (finP_matches hx).2⟩

theorem known_covered (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (paths : ∀ k, k ∈ ks ↔ c.SuppliedPath L k) :
    Covered (catalogue c.prog A ∪ ks) (Known c A L e.place) := by
  rintro k ⟨reach, req | fb⟩
  · have lit := QuerySimGiven.no_zero_of_req ⟨L.rows, hs.intake⟩ req
    exact ⟨k, Finset.mem_union_right _ ((paths k).mpr (.inl req)), finP_matches_self lit,
      fun x hx => (Key.eq_of_matches lit hx).symm ▸ (show Known c A L e.place k from ⟨reach, .inl req⟩)⟩
  · obtain ⟨p, mem, hm, all⟩ := reach_covered hs ht he paths k reach
    exact ⟨p, mem, hm, fun x hx => ⟨all x hx, .inr (finP_fallback_move hx hm fb)⟩⟩

/-- Each nonempty word costs at most twice its length. The empty word
uses the start node, and does not add a first edge. -/
theorem covered_graph {s : Finset Key} {Q : Key → Prop} (h : Covered s Q) :
    ∃ g : KeyGraph, (∀ k, Q k ↔ g.Spells k) ∧ g.size ≤ 4 + 2 * ∑ k ∈ s, k.length := by
  let ps := s.filter fun p => ∀ x, Key.Matches p x → Q x
  refine ⟨graph ps, ?_, ?_⟩
  · intro k
    rw [spells]
    constructor
    · intro q
      obtain ⟨p, hp, hm, all⟩ := h k q
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, all⟩, hm⟩
    · rintro ⟨p, hp, hm⟩
      exact (Finset.mem_filter.mp hp).2 k hm
  · have lengths := Finset.sum_le_sum_of_subset (f := List.length) (show ps ⊆ s from Finset.filter_subset ..)
    have pay := Finset.sum_le_sum (s := ps) (f := fun p => 1 + p.tail.length)
      (g := fun p => p.length + if p = [] then 1 else 0)
      (by intro p _; cases p <;> simp [Nat.add_comm])
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.mul_one, Finset.sum_ite_eq'] at pay
    have := size ps
    have := tails_card ps
    change ps.card + (∑ p ∈ ps, p.tail.length) ≤ (∑ p ∈ ps, p.length) + _ at pay
    change (∑ p ∈ ps, p.length) ≤ (∑ p ∈ s, p.length) at lengths
    have shorter : (∑ p ∈ ps, p.tail.length) ≤ ∑ p ∈ ps, p.length :=
      Finset.sum_le_sum fun p _ => by simp
    split at pay <;> omega

/-- One allowance for each of the two static catalogues. -/
noncomputable def catalogueCharge (P : Program) (A : Annotations) : Nat :=
  8 + 4 * ∑ k ∈ catalogue P A, k.length

theorem compact (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    ∃ gn gk : KeyGraph,
      (∀ k, Needed c A L e.place k ↔ gn.Spells k) ∧ (∀ k, Known c A L e.place k ↔ gk.Spells k) ∧
      gn.size + gk.size ≤ catalogueCharge c.prog A + 2 * suppliedPathWeight c L := by
  obtain ⟨ks, keys, weight⟩ := input_paths hs
  obtain ⟨gn, hn, sn⟩ := covered_graph (needed_covered hs ht he)
  obtain ⟨gk, hk, sk⟩ := covered_graph (known_covered hs ht he keys)
  refine ⟨gn, gk, hn, hk, ?_⟩
  have union : (∑ k ∈ catalogue c.prog A ∪ ks, k.length) + (∑ k ∈ catalogue c.prog A ∩ ks, k.length) =
      (∑ k ∈ catalogue c.prog A, k.length) + (∑ k ∈ ks, k.length) := Finset.sum_union_inter
  unfold catalogueCharge
  omega

theorem keyGraphsWithPaths (P : Program) (A : Annotations) : KeyGraphsWithPaths P A := by
  refine ⟨catalogueCharge P A, ?_⟩
  intro c L es eq hs ht e he
  subst P
  obtain ⟨gn, gk, hn, hk, size⟩ := compact hs ht he
  have pos : 1 ≤ queryWeight c A L es :=
    (List.length_pos_of_mem he).trans_le (Nat.le_add_right ..)
  exact ⟨gn, gk, hn, hk, size.trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
    (Nat.mul_le_mul_right _ (by decide)))⟩

end Lemma.Ir.PatternGraph
