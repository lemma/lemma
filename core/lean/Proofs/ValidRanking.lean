import Proofs.ValidRankingNumbers
import Proofs.ValidRowsApply

/-! Part 4 of `TreesValid`: a ranking of the program, from that of the meaning. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- The numbers that are used are counted: a number is the count of those before it. So there are as many
numbers as are used, in the same order. -/
theorem counted_off (V : Finset Nat) : ∃ c : Nat → Nat, Monotone c ∧ (∀ a ∈ V, ∀ b, a < b → c a < c b) ∧
    ∀ a, c a ≤ V.card := by
  refine ⟨fun a => (V.filter (· < a)).card, fun a b hab => ?_, fun a ha b hab => ?_, fun a => ?_⟩
  · refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  · refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hab⟩
    · have := hsub (Finset.mem_filter.mpr ⟨ha, hab⟩)
      exact lt_irrefl a (Finset.mem_filter.mp this).2
  · exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The level of every node: the rank, one more than that of the meaning, and the layer, which is that of
the meaning times a number `M` above all layers of terms, plus the layer of the term. The place of a
parameter is on top of its level, so above its predicates, which read at the same level. A request value
has the rank of its owner, on top of its level, or the rank 0 without an owner. The element of a `find`
is right below its operator. Every node is one of these only, by its place. -/
structure LevelsAt (t : ir.tree.Program) (p : Program) (R : Meaning.Ranking) (A : Spot → SpotInfo)
    (N : Places) (M : Nat) (level : Nat → Nat × Nat) : Prop where
  term : ∀ (s : Spot) ts (i : Nat) info, s.terms t = some ts → (A s).infos[i]? = some info →
    info.layer + 1 < M ∧
    level (N.term s i).val = (info.level.rank + 1, info.level.layer * M + info.layer)
  own : ∀ (f x : Nat) y b, p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
    level b.term.val = ((R.parameter f x).rank + 1, (R.parameter f x).layer * M + (M - 1))
  unowned : ∀ (f x : Nat) y b, p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
    b.owner = none → level b.given.val = (0, 0)
  owned : ∀ (f x : Nat) y b info, p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
    b.owner ≠ none → (A (.owner f x)).infos.getLast? = some info →
    level b.given.val = (info.level.rank + 1, info.level.layer * M + (M - 1))
  element : ∀ (s : Spot) ts (i : Nat) x info b, s.terms t = some ts → ts[i]? = some x →
    (A s).infos[i]? = some info → findBody x.form = some b →
    level (N.found s i).val = (info.level.rank + 1, info.level.layer * M + info.layer - 1)

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidRanking

open Specification Arranging ir.program Valid

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places} {M : Nat}

/-- The level of a node. -/
inductive LevelIs (t : ir.tree.Program) (p : Program) (R : Meaning.Ranking) (A : Spot → SpotInfo)
    (N : Places) (M : Nat) : Nat → Nat × Nat → Prop
  | term {s : Spot} {ts} {i : Nat} {info} : s.terms t = some ts → (A s).infos[i]? = some info →
      LevelIs t p R A N M (N.term s i).val (info.level.rank + 1, info.level.layer * M + info.layer)
  | element {s : Spot} {ts} {i : Nat} {x info b} : s.terms t = some ts → ts[i]? = some x →
      (A s).infos[i]? = some info → findBody x.form = some b →
      LevelIs t p R A N M (N.found s i).val
        (info.level.rank + 1, info.level.layer * M + info.layer - 1)
  | own {f x : Nat} {y b} : p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
      LevelIs t p R A N M b.term.val
        ((R.parameter f x).rank + 1, (R.parameter f x).layer * M + (M - 1))
  | given {f x : Nat} {y b v} : p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
      (b.owner = none → v = (0, 0)) →
      (b.owner ≠ none → ∃ info, (A (.owner f x)).infos.getLast? = some info ∧
        v = (info.level.rank + 1, info.level.layer * M + (M - 1))) →
      LevelIs t p R A N M b.given.val v

/-- What kind of node is there. -/
def tag : Term → Nat
  | .Parameter _ => 1
  | .Given _ => 2
  | _ => 0

theorem tag_term {term : Term} (h : (∀ x, term ≠ .Parameter x) ∧ ∀ x, term ≠ .Given x) :
    tag term = 0 := by
  cases term <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)

theorem term_tag (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {info : Info} (hi : (A s).infos[i]? = some info) :
    ∃ node, p.terms.val[(N.term s i).val]? = some node ∧ tag node.term = 0 := by
  obtain ⟨x, hx⟩ := info_term h.tree hs hi
  obtain ⟨term, hn, hput⟩ := term_node h.numbered hs hx
  exact ⟨_, hn, tag_term (put_term hput)⟩

theorem found_tag (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {b : Nat} (hx : ts[i]? = some x)
    (hb : findBody x.form = some b) :
    ∃ node, p.terms.val[(N.found s i).val]? = some node ∧ tag node.term = 0 := by
  obtain ⟨scope, k, hn⟩ := found_node h.numbered hs hx hb
  exact ⟨_, hn, rfl⟩

theorem own_tag (h : Valid.Setting t p P S R A N) {f x : Nat} {y : Definition} {b : Parameter}
    (hy : p.definitions.val[f]? = some y) (hb : y.parameters.val[x]? = some b) :
    (∃ node, p.terms.val[b.term.val]? = some node ∧ tag node.term = 1) ∧
    ∃ node, p.terms.val[b.given.val]? = some node ∧ tag node.term = 2 := by
  obtain ⟨u, -, z, q, ls, -, -, -, hp⟩ := parameter_of h.numbered hy hb
  obtain ⟨k, -, hn⟩ := hp.own
  obtain ⟨k', -, hn'⟩ := hp.given
  exact ⟨⟨_, hn, rfl⟩, _, hn', rfl⟩

theorem tags {e e' : Nat} {a b : Nat} (h : ∃ node, p.terms.val[e]? = some node ∧ tag node.term = a)
    (h' : ∃ node, p.terms.val[e']? = some node ∧ tag node.term = b) (he : e = e') : a = b := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨n', hn', rfl⟩ := h'
  subst he
  rw [hn] at hn'
  rw [Option.some.inj hn']

theorem level_one (h : Valid.Setting t p P S R A N) {e : Nat} {v v' : Nat × Nat}
    (hv : LevelIs t p R A N M e v) (hv' : LevelIs t p R A N M e v') : v = v' := by
  generalize he : e = e' at hv'
  cases hv with
  | term hs hi =>
    obtain ⟨x, hx⟩ := info_term h.tree hs hi
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    cases hv' with
    | term hs' hi' =>
      obtain ⟨x', hx'⟩ := info_term h.tree hs' hi'
      obtain ⟨rfl, rfl⟩ := place_one h.numbered hs hs' hlt (List.getElem?_eq_some_iff.mp hx').1 he
      rw [hi] at hi'
      rw [Option.some.inj hi']
    | element hs' hx' hi' hb' =>
      exact absurd he.symm (found_apart h.numbered hs' hs hx' hb' hlt)
    | own hy hb => exact absurd (tags (term_tag h hs hi) (own_tag h hy hb).1 he) (by omega)
    | given hy hb => exact absurd (tags (term_tag h hs hi) (own_tag h hy hb).2 he) (by omega)
  | element hs hx hi hb =>
    cases hv' with
    | term hs' hi' =>
      obtain ⟨x', hx'⟩ := info_term h.tree hs' hi'
      exact absurd he (found_apart h.numbered hs hs' hx hb (List.getElem?_eq_some_iff.mp hx').1)
    | element hs' hx' hi' hb' =>
      obtain ⟨rfl, rfl⟩ := found_one h.numbered hs hs' hx hb hx' hb' he
      rw [hi] at hi'
      rw [Option.some.inj hi']
    | own hy hq => exact absurd (tags (found_tag h hs hx hb) (own_tag h hy hq).1 he) (by omega)
    | given hy hq => exact absurd (tags (found_tag h hs hx hb) (own_tag h hy hq).2 he) (by omega)
  | own hy hq =>
    cases hv' with
    | term hs hi => exact absurd (tags (own_tag h hy hq).1 (term_tag h hs hi) he) (by omega)
    | element hs hx hi hb =>
      exact absurd (tags (own_tag h hy hq).1 (found_tag h hs hx hb) he) (by omega)
    | own hy' hq' =>
      obtain ⟨rfl, rfl⟩ := own_one h.numbered hy hq hy' hq' (.inl he)
      rfl
    | given hy' hq' =>
      exact absurd (tags (own_tag h hy hq).1 (own_tag h hy' hq').2 he) (by omega)
  | @given _ _ _ b _ hy hq h1 h2 =>
    cases hv' with
    | term hs hi => exact absurd (tags (own_tag h hy hq).2 (term_tag h hs hi) he) (by omega)
    | element hs hx hi hb =>
      exact absurd (tags (own_tag h hy hq).2 (found_tag h hs hx hb) he) (by omega)
    | own hy' hq' =>
      exact absurd (tags (own_tag h hy hq).2 (own_tag h hy' hq').1 he) (by omega)
    | given hy' hq' h1' h2' =>
      obtain ⟨rfl, rfl⟩ := own_one h.numbered hy hq hy' hq' (.inr he)
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      rw [hq] at hq'
      obtain rfl := Option.some.inj hq'
      by_cases ho : b.owner = none
      · rw [h1 ho, h1' ho]
      · obtain ⟨info, hi, rfl⟩ := h2 ho
        obtain ⟨info', hi', rfl⟩ := h2' ho
        rw [hi] at hi'
        rw [Option.some.inj hi']

/-- The heights of the variables of a scope. -/
inductive HeightsAre (t : ir.tree.Program) (p : Program) (R : Meaning.Ranking) (A : Spot → SpotInfo)
    (N : Places) (M : Nat) : Nat → List (Nat × Nat) → Prop
  | spot {s : Spot} {ts} : s.terms t = some ts → HeightsAre t p R A N M (N.scope s).val
      ((A s).heights.map fun h => (h.rank + 1, h.level * M + h.layer))
  | parameter {f x : Nat} {y b} : p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
      HeightsAre t p R A N M b.scope.val [((R.parameter f x).rank + 1, 0)]

/-- The heights of a scope are known from what scope it is. -/
theorem heights_known (h : Valid.Setting t p P S R A N) {σ : Nat} {v : List (Nat × Nat)}
    (hv : HeightsAre t p R A N M σ v) : ∃ scope, p.scopes.val[σ]? = some scope ∧
      match scope with
      | .Predicate f x => v = [((R.parameter f.val x.val).rank + 1, 0)]
      | .Body e f => ∃ (s : Spot) (ts : List ir.tree.Term) (i : Nat) (x : ir.tree.Term) (b : Nat),
          s.terms t = some ts ∧ ts[i]? = some x ∧ bodyOf x.form = some b ∧ e = N.term s i ∧
          v = (A (.body f.val b)).heights.map fun h => (h.rank + 1, h.level * M + h.layer)
      | _ => v = [] := by
  cases hv with
  | @spot s ts hs =>
    cases hb : s.isBody with
    | true =>
      cases s <;> simp only [Spot.isBody, reduceCtorEq] at hb
      next f b =>
        obtain ⟨s', ts', i, x, hf, hs', hx, hxb⟩ := body_operator h.program.used hs
        obtain ⟨u, us, hu, hus, hsc, -⟩ := operator_body h.numbered hs' hx hxb
        rw [hf] at hu
        obtain rfl := Option.some.inj hu
        exact ⟨_, hsc, s', ts', i, x, b, hs', hx, hxb, rfl, rfl⟩
    | false =>
      obtain ⟨scope, hsc, hk⟩ := spot_scope h.numbered hs hb
      refine ⟨scope, hsc, ?_⟩
      rw [h.tree.heights s ts hs hb]
      cases scope with
      | Predicate f x =>
        obtain ⟨c, rfl⟩ := hk
        simp [Spot.heights]
      | Body => exact absurd hk id
      | Provider =>
        cases s <;> simp only [Spot.isProvider, reduceCtorEq] at hk
        rfl
      | _ =>
        cases s with
        | predicate f x c => exact absurd rfl (hk.2 f x c)
        | _ => rfl
  | @parameter f x y b hy hb =>
    obtain ⟨u, rfl, z, q, ls, -, -, -, hp⟩ := parameter_of h.numbered hy hb
    obtain ⟨k, rfl, hsc⟩ := hp.scope
    exact ⟨_, hsc, rfl⟩

theorem heights_one (h : Valid.Setting t p P S R A N) {σ : Nat} {v v' : List (Nat × Nat)}
    (hv : HeightsAre t p R A N M σ v) (hv' : HeightsAre t p R A N M σ v') : v = v' := by
  obtain ⟨scope, hs, hk⟩ := heights_known h hv
  obtain ⟨scope', hs', hk'⟩ := heights_known h hv'
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  cases scope with
  | Predicate f x => rw [hk, hk']
  | Body e f =>
    obtain ⟨s, ts, i, x, b, h1, h2, h3, h4, rfl⟩ := hk
    obtain ⟨s', ts', i', x', b', h1', h2', h3', h4', rfl⟩ := hk'
    obtain ⟨rfl, rfl⟩ := place_one h.numbered h1 h1' (List.getElem?_eq_some_iff.mp h2).1
      (List.getElem?_eq_some_iff.mp h2').1 (by rw [← h4, ← h4'])
    rw [h1] at h1'
    obtain rfl := Option.some.inj h1'
    rw [h2] at h2'
    obtain rfl := Option.some.inj h2'
    rw [h3] at h3'
    rw [Option.some.inj h3']
  | _ => rw [hk, hk']

end Lemma.Proofs.ValidRanking

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- There are such levels: a place is of one term at most (`TreeAt.order`, `NumberedAs.apart`), a
parameter and its request value have terms that are of no tree, and an element is right before its
operator, where no term is. -/
theorem levels_exist (h : Setting t p P S R A N) : ∃ M level, LevelsAt t p R A N M level := by
  obtain ⟨B, hB⟩ := ValidRanking.layers_bounded h.numbered h.tree
  obtain ⟨level, hlevel⟩ := ValidRanking.function_of
    (Q := ValidRanking.LevelIs t p R A N (B + 2)) fun e v v' => ValidRanking.level_one h
  refine ⟨B + 2, level, fun s ts i info hs hi => ⟨?_, hlevel _ _ (.term hs hi)⟩,
    fun f x y b hy hb => hlevel _ _ (.own hy hb),
    fun f x y b hy hb ho => hlevel _ _ (.given hy hb (fun _ => rfl) fun hne => absurd ho hne),
    fun f x y b info hy hb ho hi => hlevel _ _
      (.given hy hb (fun hn => absurd hn ho) fun _ => ⟨info, hi, rfl⟩),
    fun s ts i x info b hs hx hi hb => hlevel _ _ (.element hs hx hi hb)⟩
  have := hB s ts i info hs hi
  omega

/-- How high the variables of a scope of the program are, as ranks and layers: those of a spot of the
scope. The scope of a predicate, and that of a body, says what spot it is of, up to the predicates of one
parameter, whose heights are the same; and the other scopes have no variables. -/
theorem heights_exist (h : Setting t p P S R A N) (M : Nat) : ∃ heights : Nat → List (Nat × Nat),
    (∀ (s : Spot) ts, s.terms t = some ts → heights (N.scope s).val =
      (A s).heights.map fun h => (h.rank + 1, h.level * M + h.layer)) ∧
    ∀ (f x : Nat) y b, p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
      heights b.scope.val = [((R.parameter f x).rank + 1, 0)] := by
  obtain ⟨heights, hh⟩ := ValidRanking.function_of
    (Q := ValidRanking.HeightsAre t p R A N M) fun σ v v' => ValidRanking.heights_one h
  exact ⟨heights, fun s ts hs => hh _ _ (.spot hs), fun f x y b hy hb => hh _ _ (.parameter hy hb)⟩

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidRanking

open Specification Arranging ir.program Valid

/-- What the ranking is made of. -/
structure Context (t : ir.tree.Program) (p : Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (A : Spot → SpotInfo) (N : Places) (M : Nat) (level : Nat → Nat × Nat)
    (heights : Nat → List (Nat × Nat)) (c₁ c₂ : Nat → Nat) (rk : Specification.Ranking) : Prop where
  setting : Valid.Setting t p P S R A N
  levels : LevelsAt t p R A N M level
  spots : ∀ (s : Spot) ts, s.terms t = some ts → heights (N.scope s).val =
    (A s).heights.map fun h => (h.rank + 1, h.level * M + h.layer)
  parameters : ∀ (f x : Nat) y b, p.definitions.val[f]? = some y → y.parameters.val[x]? = some b →
    heights b.scope.val = [((R.parameter f x).rank + 1, 0)]
  ranks : RanksAt p P R level heights c₁ c₂ rk
  mono₁ : Monotone c₁
  mono₂ : Monotone c₂
  strict₁ : ∀ e, e < p.terms.val.length → ∀ b, (level e).1 < b → c₁ (level e).1 < c₁ b
  strict₂ : ∀ e, e < p.terms.val.length → ∀ b, (level e).2 < b → c₂ (level e).2 < c₂ b

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places} {M : Nat} {level : Nat → Nat × Nat}
  {heights : Nat → List (Nat × Nat)} {c₁ c₂ : Nat → Nat} {rk : Specification.Ranking}

/-! ## Comparing -/

def Lower (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem Context.below (K : Context t p P S R A N M level heights c₁ c₂ rk) {a : Usize}
    {own : planning.ranking.Level} {v : Nat × Nat} (ha : a.val < p.terms.val.length)
    (hv : LevelAt c₁ c₂ own v) (h : Lower (level a.val) v) : IsBelow rk a (levelOf own) := by
  obtain ⟨l, hl, hl'⟩ := K.ranks.terms a.val ha
  refine ⟨l, hl, ?_⟩
  unfold Specification.Level.Below levelOf
  simp only
  rw [hl'.rank, hv.rank, hl'.layer, hv.layer]
  rcases h with h | ⟨h1, h2⟩
  · have := K.strict₁ _ ha _ h
    omega
  · exact .inr ⟨by rw [h1], K.strict₂ _ ha _ h2⟩

theorem Context.rank_below (K : Context t p P S R A N M level heights c₁ c₂ rk) {a r : Usize} {n : Nat}
    (ha : a.val < p.terms.val.length) (hr : 2 * c₁ n ≤ r.val) (h : (level a.val).1 < n) :
    HasRankBelow rk a r := by
  obtain ⟨l, hl, hl'⟩ := K.ranks.terms a.val ha
  refine ⟨l, hl, ?_⟩
  rw [hl'.rank]
  have := K.strict₁ _ ha _ h
  omega

theorem Context.at_most (K : Context t p P S R A N M level heights c₁ c₂ rk)
    {l l' : planning.ranking.Level} {v w : Nat × Nat} (hv : LevelAt c₁ c₂ l v)
    (hw : LevelAt c₁ c₂ l' w) (he : ∃ e, e < p.terms.val.length ∧ (level e).1 = v.1)
    (h : v.1 < w.1 ∨ (v.1 = w.1 ∧ v.2 ≤ w.2)) : (levelOf l).AtMost (levelOf l') := by
  unfold Specification.Level.AtMost levelOf
  simp only
  rw [hv.rank, hw.rank, hv.layer, hw.layer]
  rcases h with h | ⟨h1, h2⟩
  · obtain ⟨e, he, hev⟩ := he
    have := K.strict₁ e he w.1 (by rw [hev]; exact h)
    rw [hev] at this
    omega
  · exact .inr ⟨by rw [h1], K.mono₂ h2⟩

/-- The levels of a higher layer of the meaning are above those of a lower one. -/
theorem layer_lower {M a b x y : Nat} (h : a < b) (hx : x < M) : a * M + x < b * M + y := by
  have h1 : (a + 1) * M ≤ b * M := Nat.mul_le_mul_right M h
  rw [Nat.succ_mul] at h1
  omega

/-- A level that is below another of the meaning. -/
theorem lower_of {a b : Meaning.Level} {x y : Nat} (h : a.Below b) (hx : x < M) :
    Lower (a.rank + 1, a.layer * M + x) (b.rank + 1, b.layer * M + y) := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl (Nat.add_lt_add_right h 1)
  · exact .inr ⟨by simp only [h1], layer_lower h2 hx⟩

/-! ## Readers -/

theorem level_of {Γ Γ' : Meaning.Scope} {r : Meaning.Reader} {L : Meaning.Level} (h : Γ = Γ'.at L)
    (hr : Γ.reader = some r) : r.level = L := by
  rw [h] at hr
  obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.mp hr
  rfl

theorem at_one {Γ : Meaning.Scope} {r : Meaning.Reader} {L L' : Meaning.Level}
    (hr : Γ.reader = some r) (h : Γ.at L = Γ.at L') : L = L' :=
  level_of h (r := { r with level := L }) (by simp [Meaning.Scope.at, hr])

theorem Context.reader (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) (L : Meaning.Level) :
    ∃ r, ((A s).scope.at L).reader = some r ∧ r.ranking = R ∧ r.level = L ∧
      (s.isBody = false → r.provider = s.isProvider) := by
  obtain ⟨r, hr, h1, h2⟩ := (K.setting.tree.scope s ts hs).reader
  exact ⟨{ r with level := L }, by simp [Meaning.Scope.at, hr], h1, rfl, h2⟩

/-! ## Roots -/

theorem root_of {s : Spot} {ts : List ir.tree.Term} (hs : s.terms t = some ts) :
    N.root t s = N.term s (ts.length - 1) := by
  unfold Places.root
  rw [hs]
  rfl

theorem last_at {B : Type} {l : List B} {a : B} (h : l.getLast? = some a) :
    l[l.length - 1]? = some a := by
  rw [← List.getLast?_eq_getElem?]
  exact h

/-- The last term of a spot. -/
theorem Context.last (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {x : ir.tree.Term} {info : Info}
    (hx : ts.getLast? = some x) (hi : (A s).infos.getLast? = some info) :
    ts[ts.length - 1]? = some x ∧ (A s).infos[ts.length - 1]? = some info := by
  refine ⟨last_at hx, ?_⟩
  rw [← (K.setting.tree.typed s ts hs).length]
  exact last_at hi

/-- What is asked of a spot, with its last term. -/
theorem Context.root (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) (hb : s.isBody = false)
    (hl : s.isLiteral = false) : ∃ h info x, Demand t P S R s h ∧ ts[ts.length - 1]? = some x ∧
      (A s).infos[ts.length - 1]? = some info ∧ (A s).infos.getLast? = some info ∧
      h.term = info.term ∧ (∀ r, h.scope.reader = some r → r.level = info.level) ∧
      (N.root t s).val < p.terms.val.length ∧ info.layer + 1 < M ∧
      level (N.root t s).val = (info.level.rank + 1, info.level.layer * M + info.layer) := by
  obtain ⟨h, hd, x, info, hx, hi, hask⟩ := K.setting.tree.demand s ts hs hb hl
  obtain ⟨h1, h2⟩ := K.last hs hx hi
  obtain ⟨h3, h4⟩ := K.levels.term s ts _ info hs h2
  refine ⟨h, info, x, hd, h1, h2, hi, hask.term, fun r hr => level_of hask.scope hr, ?_, h3, ?_⟩
  · rw [root_of hs]
    exact place_lt K.setting.numbered hs (List.getElem?_eq_some_iff.mp h1).1
  · rw [root_of hs]
    exact h4

theorem Context.own_level (K : Context t p P S R A N M level heights c₁ c₂ rk) {f x : Nat}
    {y : Definition} {b : Parameter} (hy : p.definitions.val[f]? = some y)
    (hb : y.parameters.val[x]? = some b) : b.term.val < p.terms.val.length ∧
      level b.term.val = ((R.parameter f x).rank + 1, (R.parameter f x).layer * M + (M - 1)) := by
  obtain ⟨⟨node, hn, -⟩, -⟩ := own_tag K.setting hy hb
  exact ⟨(List.getElem?_eq_some_iff.mp hn).1, K.levels.own f x y b hy hb⟩

theorem Context.result_level (K : Context t p P S R A N M level heights c₁ c₂ rk) {f r : Nat}
    {y : Definition} {o : Outlet} (hy : p.definitions.val[f]? = some y)
    (ho : y.outlets.val[r]? = some o) : o.body.val < p.terms.val.length ∧ ∃ layer, layer + 1 < M ∧
      level o.body.val = ((R.result f r).rank + 1, (R.result f r).layer * M + layer) := by
  obtain ⟨u, rfl, z, ls, _, _, _, _, hz, hd⟩ := definition_of K.setting.numbered hy
  have hlt := (List.getElem?_eq_some_iff.mp ho).1
  rw [hd.outlets.1] at hlt
  have hq := List.getElem?_eq_getElem hlt
  obtain ⟨-, -, hbody⟩ := hd.outlets.2 r _ _ hq ho
  obtain ⟨h, info, x, hdem, -, -, -, -, hlev, hlt', hM, hl⟩ := K.root (terms_result hz hq) rfl rfl
  have : info.level = R.result u.val r := by
    cases hdem with
    | result => exact (hlev _ rfl).symm
  rw [hbody]
  exact ⟨hlt', info.layer, hM, by rw [hl, this]⟩

/-! ## Parts -/

/-- A part of a term, at a place, is as a rule asks. -/
def PartAt (t : ir.tree.Program) (A : Spot → SpotInfo) (N : Places) (s : Spot)
    (ts : List ir.tree.Term) (info : Info) (a : Usize) (h : Hyp) : Prop :=
  ∃ j x c, a = N.term s j ∧ ts[j]? = some x ∧ (A s).infos[j]? = some c ∧
    AsAsked (s.site t).count (A s).scope (c, x.ty) h ∧ c.layer < info.layer

/-- What is known of a part, with its type. -/
def partInfo (ts : List ir.tree.Term) (infos : List Info) (j : Nat) : Option (Info × Ty) := do
  let x ← ts[j]?
  let info ← infos[j]?
  some (info, x.ty)

theorem parts_in {s : Spot} {ts : List ir.tree.Term} {info : Info} {Q : Info × Ty → Hyp → Prop}
    (hlen : (A s).infos.length = ts.length) : ∀ {l : List Nat} {hs : List Hyp},
    (∀ j ∈ l, j < ts.length) → List.Forall₂ Q (l.filterMap (partInfo ts (A s).infos)) hs →
    (∀ c ∈ l.filterMap (partInfo ts (A s).infos), c.1.layer < info.layer) →
    List.Forall₂ (fun a h => ∃ j x c, a = N.term s j ∧ ts[j]? = some x ∧ (A s).infos[j]? = some c ∧
      Q (c, x.ty) h ∧ c.layer < info.layer) (l.map (N.term s)) hs ∧
    ∀ c, (l.filterMap (partInfo ts (A s).infos)).head? = some c → ∃ j x,
      (l.map (N.term s)).head? = some (N.term s j) ∧ ts[j]? = some x ∧
        (A s).infos[j]? = some c.1 := by
  intro l
  induction l with
  | nil =>
    intro hs _ h _
    cases h
    exact ⟨.nil, fun c hc => by cases hc⟩
  | cons j l ih =>
    intro hs hl h hlayer
    have hj := hl j (by simp)
    have h1 := List.getElem?_eq_getElem hj
    have h2 := List.getElem?_eq_getElem (l := (A s).infos) (i := j) (by omega)
    have he : partInfo ts (A s).infos j = some ((A s).infos[j], (ts[j]).ty) := by
      simp [partInfo, h1, h2]
    rw [List.filterMap_cons_some he] at h hlayer ⊢
    cases h with
    | cons hq hqs =>
      obtain ⟨h3, -⟩ := ih (fun j hj => hl j (by simp [hj])) hqs
        (fun c hc => hlayer c (List.mem_cons_of_mem _ hc))
      refine ⟨.cons ⟨j, _, _, rfl, h1, h2, hq, hlayer _ List.mem_cons_self⟩ h3, fun c hc => ?_⟩
      obtain rfl := Option.some.inj hc
      exact ⟨j, _, rfl, h1, h2⟩

theorem parts_at (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) :
    List.Forall₂ (PartAt t A N s ts info) ((partsOf ts i).map (N.term s)) info.parts ∧
    ∀ c, (partInfos ts (A s).infos i).head? = some c → ∃ j x,
      ((partsOf ts i).map (N.term s)).head? = some (N.term s j) ∧
        ts[j]? = some x ∧ (A s).infos[j]? = some c.1 := by
  have hT := h.tree.typed s ts hs
  have hn := hT.node i x info hx hi
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  exact parts_in hT.length (fun j hj => lt_trans (parts_before hj) hlt) hn.asked hn.layers

theorem Context.part (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {info : Info} {a : Usize} {h : Hyp}
    (hp : PartAt t A N s ts info a h) : a.val < p.terms.val.length ∧ ∃ c : Info,
      level a.val = (c.level.rank + 1, c.level.layer * M + c.layer) ∧ c.layer < info.layer ∧
      (∀ r, h.scope.reader = some r → r.level = c.level) := by
  obtain ⟨j, x, c, rfl, hx, hc, hask, hlt⟩ := hp
  exact ⟨place_lt K.setting.numbered hs (List.getElem?_eq_some_iff.mp hx).1, c,
    (K.levels.term s ts j c hs hc).2, hlt, fun r hr => level_of hask.scope hr⟩

/-- A part that is read at the level of its term is below it. -/
theorem Context.part_below (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {info : Info} {a : Usize} {h : Hyp}
    (hp : PartAt t A N s ts info a h) (hΓ : h.scope = (A s).scope.at info.level) :
    a.val < p.terms.val.length ∧
      Lower (level a.val) (info.level.rank + 1, info.level.layer * M + info.layer) := by
  obtain ⟨ha, c, hl, hlt, hr⟩ := K.part hs hp
  obtain ⟨r, hr1, -, hr2, -⟩ := K.reader hs info.level
  have := hr r (by rw [hΓ]; exact hr1)
  rw [hr2] at this
  refine ⟨ha, .inr ⟨by rw [hl, this], ?_⟩⟩
  rw [hl, ← this]
  exact Nat.add_lt_add_left hlt _

theorem put_parts {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {form : ir.tree.Form} {ps : List Usize} {term : Term}
    (h : Put bodies literal found form ps term) {a : Usize} (ha : a ∈ Specification.parts term) :
    a ∈ ps ∧ ∀ y, form ≠ .Apply y := by
  cases h with
  | apply => simp [Specification.parts] at ha
  | freshOwned =>
    simp only [Specification.parts, Option.toList_some, List.mem_append, List.mem_singleton] at ha
    exact ⟨by rcases ha with h | h <;> simp [h], fun _ => nofun⟩
  | sumOwned =>
    simp only [Specification.parts, List.mem_singleton] at ha
    exact ⟨by simp [ha], fun _ => nofun⟩
  | _ =>
    refine ⟨?_, fun _ => nofun⟩
    first
    | exact ha
    | simpa [Specification.parts] using ha

theorem composes_apply {site : TreeSite} {form : ir.tree.Form} {Ts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes site form Ts T) (hf : ∀ y, form ≠ .Apply y) :
    ∀ f n arguments providers, T ≠ .apply f n arguments providers := by
  cases h with
  | apply => exact absurd rfl (hf _)
  | _ => exact fun _ _ _ _ => nofun

/-! ## One term -/

/-- A term of a spot, with its node and its level. -/
structure Here (t : ir.tree.Program) (p : Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (A : Spot → SpotInfo) (N : Places) (M : Nat) (level : Nat → Nat × Nat)
    (heights : Nat → List (Nat × Nat)) (c₁ c₂ : Nat → Nat) (rk : Specification.Ranking) (s : Spot)
    (ts : List ir.tree.Term) (i : Nat) (x : ir.tree.Term) (info : Info) (node : Node)
    (own : planning.ranking.Level) : Prop where
  context : Context t p P S R A N M level heights c₁ c₂ rk
  spot : s.terms t = some ts
  term : ts[i]? = some x
  known : (A s).infos[i]? = some info
  scope : node.scope = N.scope s
  put : Put (N.body t s.definition) (N.literal t) (N.found s i) x.form
    ((partsOf ts i).map (N.term s)) node.term
  node : NodeAt p P S R (N.term s i) node ((A s).scope.at info.level) info.term info.parts info.body
    info.literals
  level : LevelAt c₁ c₂ own (info.level.rank + 1, info.level.layer * M + info.layer)

variable {s : Spot} {ts : List ir.tree.Term} {i : Nat} {x : ir.tree.Term} {info : Info} {node : Node}
  {own : planning.ranking.Level}

theorem Here.rank (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own) :
    own.rank.val = 2 * c₁ (info.level.rank + 1) + 1 := H.level.rank

/-- What reads provider terms is in the scope of one. -/
theorem Here.provider (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    (hb : ((A s).scope.at info.level).body = false)
    (hp : ∀ r, ((A s).scope.at info.level).reader = some r → r.provider = true) :
    InProvider p node := by
  have hsc := H.context.setting.tree.scope s ts H.spot
  have hbody : s.isBody = false := hsc.body.symm.trans hb
  obtain ⟨r, hr, -, -, hpr⟩ := H.context.reader H.spot info.level
  have hprov := (hpr hbody).symm.trans (hp r hr)
  obtain ⟨scope, hs, hk⟩ := spot_scope H.context.setting.numbered H.spot hbody
  rw [← H.scope] at hs
  cases scope with
  | Provider d => exact ⟨d, hs⟩
  | Predicate f x =>
    obtain ⟨c, rfl⟩ := hk
    cases hprov
  | Body => exact absurd hk id
  | Root => rw [hk.1] at hprov; cases hprov
  | Definition => rw [hk.1] at hprov; cases hprov

/-- The parts of a term are below it. -/
theorem Here.parts (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own) :
    ∀ a ∈ Specification.parts node.term, IsBelow rk a (levelOf own) := by
  intro a ha
  obtain ⟨hmem, hform⟩ := put_parts H.put ha
  have hn := (H.context.setting.tree.typed s ts H.spot).node i x info H.term H.known
  obtain ⟨h, hh, hpart⟩ := WrittenTypes.forall_mem'
    (parts_at H.context.setting H.spot H.term H.known).1 hmem
  obtain ⟨-, -, hΓ⟩ := rule_scopes hn.rule h hh
  obtain ⟨hlt, hlow⟩ := H.context.part_below H.spot hpart (hΓ (composes_apply hn.composes hform))
  exact H.context.below hlt H.level hlow

theorem Here.definition (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {definition : Definition} (h : scopeDefinition p node.scope = some definition) :
    ∃ d : Usize, p.definitions.val[d.val]? = some definition ∧
      ((A s).scope.at info.level).definition = some d.val ∧
      WrittenTypes.countOf p ((A s).scope.at info.level) = definition.parameters.val.length := by
  obtain ⟨scope, hs, hd, -⟩ := H.node.scope.scope
  unfold scopeDefinition at h
  simp only [hs, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨d, hds, hdef⟩ := h
  rw [hds] at hd
  exact ⟨d, hdef, hd, WrittenTypes.count_of hdef hd⟩

theorem Here.read (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own) {l : Usize}
    (ht : node.term = .Read l) : ∃ definition f, scopeDefinition p node.scope = some definition ∧
      (fields definition)[l.val]? = some f ∧ IsBelow rk f.2.2 (levelOf own) := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  obtain ⟨definition, hdef, hl⟩ := hsc
  obtain ⟨d, hd, hΓ, hcount⟩ := H.definition hdef
  refine ⟨definition, _, hdef, List.getElem?_eq_getElem hl, ?_⟩
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht, hcount] at hf
  have hr := H.node.rule
  obtain ⟨r, hr1, hr2, hr3, -⟩ := H.context.reader H.spot info.level
  have hfield := List.getElem?_eq_getElem hl
  generalize info.term = T at hf hr
  generalize writtenType _ node.ty = τ at hr
  generalize info.parts = ps, info.body = bd, info.literals = lits at hr
  generalize (fields definition)[l.val] = f at hfield
  unfold fields at hfield
  cases hf with
  | parameter hlt =>
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
      List.getElem?_eq_getElem hlt] at hfield
    obtain rfl := Option.some.inj hfield
    cases hr with
    | parameter h1 h2 h3 hbelow =>
      rw [hΓ] at h1
      obtain rfl := Option.some.inj h1
      have hb := hbelow r hr1
      rw [hr2, hr3] at hb
      obtain ⟨hlt', hlev⟩ := H.context.own_level hd (List.getElem?_eq_getElem hlt)
      have hM := (H.context.levels.term s ts i info H.spot H.known).1
      refine H.context.below hlt' H.level ?_
      simp only [hlev]
      exact lower_of hb (by omega)
  | @result _ n hln =>
    rw [List.getElem?_append_right (by simp [hln]), List.getElem?_map, List.length_map] at hfield
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hfield
    rw [show l.val - definition.parameters.val.length = n by omega] at ho
    cases hr with
    | result h1 h2 h3 hbelow =>
      rw [hΓ] at h1
      obtain rfl := Option.some.inj h1
      have hb := hbelow r hr1
      rw [hr2, hr3] at hb
      obtain ⟨hlt', layer, hM, hlev⟩ := H.context.result_level hd ho
      refine H.context.below hlt' H.level ?_
      simp only [hlev]
      exact lower_of hb (by omega)

/-! ## Variables -/

/-- The rank of what a variable is bound to is that of a node. -/
theorem Context.heights_levels (K : Context t p P S R A N M level heights c₁ c₂ rk) :
    ∀ (n : Nat) (s : Spot) (ts : List ir.tree.Term), (N.scope s).val = n → s.terms t = some ts →
      ∀ h ∈ (A s).heights, (∃ e, e < p.terms.val.length ∧ (level e).1 = h.rank + 1) ∧
        (h.layer = 0 ∨ h.layer < M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s ts hn hs h hh
    cases hb : s.isBody with
    | false =>
      rw [K.setting.tree.heights s ts hs hb] at hh
      cases s with
      | predicate f x c =>
        simp only [Spot.heights, List.mem_singleton] at hh
        subst hh
        simp only [Spot.terms, Spot.parameterAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨q, ⟨z, hz, hq⟩, -⟩ := hs
        obtain ⟨u, rfl, y, ls, _, _, _, _, hy, hd⟩ := definition_at K.setting.numbered hz
        have hlt := (List.getElem?_eq_some_iff.mp hq).1
        rw [← hd.parameters.1] at hlt
        obtain ⟨h1, h2⟩ := K.own_level hy (List.getElem?_eq_getElem hlt)
        exact ⟨⟨_, h1, by rw [h2]⟩, .inl rfl⟩
      | body => cases hb
      | _ => simp [Spot.heights] at hh
    | true =>
      cases s <;> simp only [Spot.isBody, reduceCtorEq] at hb
      next f b =>
        obtain ⟨s', ts', i, x, hf, hs', hx, hxb⟩ := body_operator K.setting.program.used hs
        obtain ⟨u, us, hu, hus, -, hlt⟩ := operator_body K.setting.numbered hs' hx hxb
        rw [hf] at hu
        obtain rfl := Option.some.inj hu
        obtain ⟨info, hi⟩ := term_info K.setting.tree hs' hx
        have hbody := K.setting.tree.body s' ts' i x info u.val b us hs' hx hi hf hxb hus
        obtain ⟨c, hc, hheights⟩ := hbody.heights
        rw [hheights, List.mem_append, List.mem_singleton] at hh
        rcases hh with hh | rfl
        · exact ih _ (by omega) s' ts' rfl hs' h hh
        · obtain ⟨j, x', -, hx', hc'⟩ := (parts_at K.setting hs' hx hi).2 c hc
          obtain ⟨hM, hlev⟩ := K.levels.term s' ts' j c.1 hs' hc'
          exact ⟨⟨(N.term s' j).val,
            place_lt K.setting.numbered hs' (List.getElem?_eq_some_iff.mp hx').1,
            by rw [hlev]; rfl⟩, .inr (by simp only [Info.height]; omega)⟩

/-- The levels of the variables of a spot. -/
theorem Context.variables (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) : ∃ ls,
      rk.«variables».val[(N.scope s).val]? = some ls ∧
      variableLevels rk (N.scope s) = ls.val ∧
      List.Forall₂ (fun l h => LevelAt c₁ c₂ l (h.rank + 1, h.level * M + h.layer)) ls.val
        (A s).heights := by
  obtain ⟨scope, hscope, -⟩ := (K.setting.scopeAs hs).1.scope
  have hlt := (List.getElem?_eq_some_iff.mp hscope).1
  have hlen : (heights (N.scope s).val).length ≤ Usize.max := by
    rw [K.spots s ts hs, List.length_map, heights_variables K.setting hs]
    unfold variablesOf
    split
    · next vs _ => exact vs.property
    · simp
  obtain ⟨ls, hls, hall⟩ := K.ranks.scopes _ hlt hlen
  refine ⟨ls, hls, ?_, ?_⟩
  · unfold variableLevels
    rw [hls]
  · rw [K.spots s ts hs, List.forall₂_map_right_iff] at hall
    exact hall

/-- The same heights are not higher. -/
theorem Context.same (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {l l' : planning.ranking.Level} {h : Height}
    (hh : h ∈ (A s).heights) (hl : LevelAt c₁ c₂ l (h.rank + 1, h.level * M + h.layer))
    (hl' : LevelAt c₁ c₂ l' (h.rank + 1, h.level * M + h.layer)) :
    (levelOf l).AtMost (levelOf l') :=
  K.at_most hl hl' (K.heights_levels _ s ts rfl hs h hh).1 (.inr ⟨rfl, le_rfl⟩)

theorem Here.binder (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {k : Usize} (ht : node.term = .Binder k) : ∃ v, (variableLevels rk node.scope)[k.val]? = some v ∧
      (levelOf v).AtMost (levelOf own) := by
  have hform : x.form = .Binder k := by
    have := H.put
    rw [ht] at this
    generalize x.form = form, (partsOf ts i).map (N.term s) = ps at this
    cases this
    rfl
  have hn := (H.context.setting.tree.typed s ts H.spot).node i x info H.term H.known
  obtain ⟨h, hh, hle⟩ := hn.binder k hform
  obtain ⟨ls, -, hls, hall⟩ := H.context.variables H.spot
  obtain ⟨v, hv, hlev⟩ := ValidRowsLists.nth_of hall hh
  obtain ⟨he, hlayer⟩ := H.context.heights_levels _ s ts rfl H.spot h (List.mem_of_getElem? hh)
  have hM := (H.context.levels.term s ts i info H.spot H.known).1
  refine ⟨v, by rw [H.scope, hls]; exact hv, H.context.at_most hlev H.level he ?_⟩
  rcases hle with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact .inl (Nat.add_lt_add_right h1 1)
  · refine .inr ⟨congrArg (· + 1) h1, le_of_lt (layer_lower h2 ?_)⟩
    omega
  · refine .inr ⟨congrArg (· + 1) h1, ?_⟩
    simp only [Info.height] at h2 h3
    simp only [h2]
    omega

theorem nth_left {B C : Type} {Q : B → C → Prop} {xs : List B} {ys : List C}
    (h : List.Forall₂ Q xs ys) {i : Nat} {x : B} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ Q x y := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨_, List.getElem?_eq_getElem (by omega), hget i hl (by omega)⟩

/-! ## Implicit parameters and units -/

theorem Context.unit_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {F u own : Usize}
    (hu : unitOf p F u ≠ none) {n : Nat} (hb : Meaning.UnitBelow P R F.val u.val n)
    (hown : 2 * c₁ (n + 1) < own.val) : UnitRanked p rk F u own := by
  rcases unit_means K.setting.written F u with ⟨h1, -⟩ | ⟨unit, scale, h1, h2, h3⟩
  · exact absurd h1 hu
  · refine ⟨unit, h1, fun ds hds => ?_⟩
    rw [hds] at h3
    cases h3 with
    | dynamic =>
      have hlt := hb _ h2
      unfold unitOf at h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨y, hy, hunit⟩ := h1
      obtain ⟨rs, hrs, hall⟩ := K.ranks.units F.val y hy
      obtain ⟨r, hr, hrv⟩ := hall u.val (List.getElem?_eq_some_iff.mp hunit).1
      refine ⟨r, ?_, ?_⟩
      · unfold unitRank
        simp only [hrs, Option.bind_eq_bind, Option.bind_some]
        exact hr
      · rw [hrv]
        have := K.mono₁ (show R.unit F.val u.val + 1 ≤ n + 1 by omega)
        omega

theorem Here.unit (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {F u : Usize} (hu : unitOf p F u ≠ none)
    (hb : ((A s).scope.at info.level).UnitBelow P F.val u.val) : UnitRanked p rk F u own.rank := by
  obtain ⟨r, hr1, hr2, hr3, -⟩ := H.context.reader H.spot info.level
  have := hb r hr1
  rw [hr2, hr3] at this
  refine H.context.unit_ranked hu this ?_
  rw [H.rank]
  omega

theorem Here.quantity (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {q : Quantity} (ht : node.term = .Quantity q) : UnitRanked p rk q.family q.unit own.rank := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht] at hf
  have hr := H.node.rule
  refine H.unit hsc ?_
  generalize info.term = T at hf hr
  generalize writtenType _ node.ty = τ at hr
  generalize info.parts = ps, info.body = bd, info.literals = lits at hr
  cases hf with
  | quantity =>
    cases hr with
    | quantity _ _ _ _ hb => exact hb

theorem Here.magnitude (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {m : Magnitude} (ht : node.term = .Magnitude m) : UnitRanked p rk m.family m.unit own.rank := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht] at hf
  have hr := H.node.rule
  refine H.unit hsc ?_
  generalize info.term = T at hf hr
  generalize writtenType _ node.ty = τ at hr
  generalize info.parts = ps, info.body = bd, info.literals = lits at hr
  cases hf with
  | magnitude =>
    cases hr with
    | magnitude _ _ hb => exact hb

theorem Here.implicit (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {g : Usize} (ht : node.term = .Implicit g) :
    ∃ i, rk.implicits.val[g.val]? = some i ∧ i.rank.val < own.rank.val := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht] at hf
  have hr := H.node.rule
  obtain ⟨r, hr1, hr2, hr3, -⟩ := H.context.reader H.spot info.level
  obtain ⟨j, hj, hrank, -⟩ := H.context.ranks.implicits g.val hsc
  refine ⟨j, hj, ?_⟩
  generalize info.term = T at hf hr
  generalize writtenType _ node.ty = τ at hr
  generalize info.parts = ps, info.body = bd, info.literals = lits at hr
  cases hf with
  | implicit =>
    cases hr with
    | implicit _ hb =>
      have := hb r hr1
      rw [hr2, hr3] at this
      rw [hrank, H.rank]
      have := H.context.mono₁ (show R.implicit g.val + 1 ≤ info.level.rank + 1 by omega)
      omega

/-! ## Projections -/

theorem Context.field_rank (K : Context t p P S R A N M level heights c₁ c₂ rk) {d : Usize}
    {definition : Definition} (hd : p.definitions.val[d.val]? = some definition) {label : Usize}
    {f : Usize × Ty × Usize} (hf : fieldOf definition label = some f) : ∃ n,
      Meaning.FieldRank P R d.val label.val n ∧ f.2.2.val < p.terms.val.length ∧
      (level f.2.2.val).1 = n + 1 := by
  obtain ⟨D, hD, hw⟩ := written_definition K.setting.written hd
  rcases WrittenTypes.written_label hw hf with ⟨x, q, hx, rfl, hfield⟩ | ⟨r, o, hx, rfl, hfield⟩
  · obtain ⟨h1, h2⟩ := K.own_level hd hx
    exact ⟨_, .parameter hD hfield, h1, by simp only [h2]⟩
  · obtain ⟨h1, layer, -, h2⟩ := K.result_level hd hx
    exact ⟨_, .result hD hfield, h1, by simp only [h2]⟩

/-- A field that is read in another instance is below, or may recur. -/
theorem Here.field (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {a label d : Usize} {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds)
    (hd : d ∈ ds.val) {recursive : Prop}
    (hb : ((A s).scope.at info.level).FieldBelow P d.val label.val recursive)
    (hr : recursive → MayRecur p rk node a) : ∃ definition f,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      HasFieldRank rk f.2.2 own.rank (MayRecur p rk node a) := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  obtain ⟨definition, hdef, hf⟩ := hsc d hd
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hf
  refine ⟨definition, f, hdef, hf, ?_⟩
  obtain ⟨n, hn, hlt, hlev⟩ := H.context.field_rank hdef hf
  obtain ⟨r, hr1, hr2, hr3, -⟩ := H.context.reader H.spot info.level
  have hbelow := hb r hr1 n (by rw [hr2]; exact hn)
  rw [hr3] at hbelow
  obtain ⟨l, hl, hl'⟩ := H.context.ranks.terms _ hlt
  refine ⟨l, hl, ?_⟩
  have hlow : n < info.level.rank → l.rank.val < own.rank.val := by
    intro h
    have := H.context.strict₁ _ hlt (info.level.rank + 1) (by rw [hlev]; omega)
    rw [hl'.rank, H.rank]
    omega
  rcases hbelow with h | ⟨h, hle⟩
  · exact .inl (hlow h)
  · rcases Nat.lt_or_eq_of_le hle with h' | rfl
    · exact .inl (hlow h')
    · exact .inr ⟨hr h, UScalar.eq_of_val_eq (by rw [hl'.rank, H.rank, hlev])⟩

/-- The node of a part. -/
theorem part_node (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {info : Info} {a : Usize} {hyp : Hyp}
    (hp : PartAt t A N s ts info a hyp) : ∃ n, p.terms.val[a.val]? = some n ∧
      (∃ c parts body literals, NodeAt p P S R a n c hyp.term parts body literals) ∧
      (writtenType (s.site t).count n.ty).Fits hyp.ty := by
  obtain ⟨j, x, c, rfl, hx, hc, hask, -⟩ := hp
  obtain ⟨n, hn, -, hty, ha⟩ := h.node hs hx hc
  refine ⟨n, hn, ?_, by rw [hty]; exact hask.fits⟩
  rw [hask.term]
  exact ⟨_, _, _, _, ha⟩

theorem Here.project (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {a label : Usize} {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds) :
    ∀ d ∈ ds.val, ∃ definition f, p.definitions.val[d.val]? = some definition ∧
      fieldOf definition label = some f ∧ HasFieldRank rk f.2.2 own.rank (MayRecur p rk node a) := by
  intro d hd
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht] at hf
  have hr := H.node.rule
  have hproject := H.node.project a label ds ht
  have hparts := (parts_at H.context.setting H.spot H.term H.known).1
  have hput := H.put
  rw [ht] at hput
  generalize hT : info.term = T at hf hr
  generalize writtenType _ node.ty = τ at hr
  generalize info.body = bd, info.literals = lits at hr
  generalize info.parts = hyps at hr hproject hparts
  generalize x.form = form, (partsOf ts i).map (N.term s) = places at hput hparts
  cases hput
  cases hf with
  | project =>
    cases hr with
    | @project _ _ dsN _ hfields hbelow =>
      cases hparts with
      | cons hpart _ =>
        have hds : dsN = numbersOf ds.val := by
          rcases hproject _ (List.mem_singleton.mpr rfl) with h1 | ⟨d, -, h1⟩
          · simpa using h1
          · cases h1
        subst hds
        refine H.field ht hd (hbelow d.val (WrittenTypes.mem_numbers.mpr hd)) ?_
        rintro ⟨hprov, hbody, g, rfl, happlied⟩
        obtain ⟨n, hn, ⟨_, _, _, _, hna⟩, -⟩ := part_node H.context.setting H.spot hpart
        refine ⟨n, hn, .inr ⟨H.provider hbody hprov, ?_⟩⟩
        have hf' := WrittenTypes.form_at hna.term hn
        obtain ⟨scope, -, -, hsc⟩ := node_scoped hna
        simp only at hf'
        generalize hnt : n.term = term at hf' hsc
        generalize hg : Meaning.Term.implicit g = T' at hf'
        cases hf' <;> cases hg
        next g _ =>
          obtain ⟨j, hj, -, happ⟩ := H.context.ranks.implicits g.val hsc
          exact ⟨g, j, rfl, hj, happ.mpr happlied⟩
    | @projectRow _ _ dN _ hfield hbelow =>
      cases hparts with
      | cons hpart _ =>
        obtain ⟨d', hds, rfl⟩ : ∃ d : Usize, ds.val = [d] ∧ d.val = dN := by
          rcases hproject _ (List.mem_singleton.mpr rfl) with h1 | ⟨d, h1, h2⟩
          · cases h1
          · exact ⟨d, h1, by simpa using h2.symm⟩
        rw [hds, List.mem_singleton] at hd
        subst hd
        refine H.field ht (by rw [hds]; simp) hbelow fun _ => ?_
        obtain ⟨n, hn, -, hfit⟩ := part_node H.context.setting H.spot hpart
        obtain ⟨-, h2⟩ := ValidRowsLists.fits_item hfit
        have hrow := base_fits_of (b := .Row d) h2
        refine ⟨n, hn, .inl fun hno => ?_⟩
        unfold Specification.Rowless at hno
        generalize n.ty.base = E at hrow hno
        cases hrow with
        | row => exact hno _ rfl

/-! ## Applications -/

/-- What binds an implicit parameter is below it. -/
theorem Context.bound_below (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {j : Nat} {x : ir.tree.Term} {c : Info}
    (hx : ts[j]? = some x) (hc : (A s).infos[j]? = some c) {g : Usize}
    (hg : g.val < p.implicits.val.length) (hr : c.level.rank < R.implicit g.val)
    (hb : Meaning.Binds P g.val c.term) : BoundBelow p rk (N.term s j) g := by
  obtain ⟨i, hi, hrank, happ⟩ := K.ranks.implicits g.val hg
  refine ⟨i, hi, K.rank_below (n := R.implicit g.val + 1)
    (place_lt K.setting.numbered hs (List.getElem?_eq_some_iff.mp hx).1) hrank.ge ?_, fun h => ?_⟩
  · rw [(K.levels.term s ts j c hs hc).2]
    exact Nat.add_lt_add_right hr 1
  · obtain ⟨f, n, arguments, providers, he⟩ := happ.mp h c.term hb
    have hw := K.setting.writtenTerm hs hc
    rw [he] at hw
    obtain ⟨node, a, hn, ht, -⟩ := written_apply hw
    exact ⟨node, a, hn, ht⟩

theorem put_arguments {literal : Nat → Option Usize} {xs : List ir.tree.Argument} {ps : List Usize}
    {ys : List Argument} (h : PutArguments literal xs ps ys) :
    ps = (ys.filter fun x => !x.literal).map (·.term) ∧ ∀ b ∈ ys, b.literal = true →
      ∃ z ∈ xs, ∃ k, z.literal = some k ∧ z.parameter = b.parameter ∧ literal k.val = some b.term := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => (by cases h)⟩
  | part hl _ ih =>
    obtain ⟨rfl, h⟩ := ih
    refine ⟨by simp, fun b hb hbl => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · cases hbl
    · obtain ⟨z, hz, hk⟩ := h b hb hbl
      exact ⟨z, List.mem_cons_of_mem _ hz, hk⟩
  | literal hl hlit _ ih =>
    obtain ⟨rfl, h⟩ := ih
    refine ⟨by simp, fun b hb hbl => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, _, hl, rfl, hlit⟩
    · obtain ⟨z, hz, hk⟩ := h b hb hbl
      exact ⟨z, List.mem_cons_of_mem _ hz, hk⟩

/-- A literal argument has a rank that is not higher than the rule asks. -/
theorem Context.literal_rank (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info}
    (hx : ts[i]? = some x) (hi : (A s).infos[i]? = some info) {a : ir.tree.Application}
    (ha : x.form = .Apply a) {z : ir.tree.Argument} (hz : z ∈ a.arguments.val) {k e : Usize}
    (hk : z.literal = some k) (he : N.literal t a.definition.val k.val = some e) :
    e.val < p.terms.val.length ∧ ∃ u ∈ info.literals, u.parameter = z.parameter.val ∧
      (level e.val).1 ≤ u.level.rank + 1 := by
  obtain ⟨u, hu, hup, us, z', l, hus, hlast, hlast', -, hrank, -⟩ :=
    K.setting.tree.literal s ts i x info hs hx hi a ha z hz k hk
  unfold Places.literal Places.rootOf at he
  rw [hus] at he
  obtain rfl := Option.some.inj he
  obtain ⟨h1, h2⟩ := K.last hus hlast hlast'
  rw [root_of hus]
  refine ⟨place_lt K.setting.numbered hus (List.getElem?_eq_some_iff.mp h1).1, u, hu, hup, ?_⟩
  rw [(K.levels.term _ us _ l hus h2).2]
  exact Nat.add_le_add_right hrank 1

theorem Here.apply (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {y : Application} (ht : node.term = .Apply y) : ProvidersRanked p rk y.providers.val ∧
      ∃ callee, p.definitions.val[y.definition.val]? = some callee ∧
        ∀ a ∈ y.arguments.val, ∃ parameter,
          callee.parameters.val[a.parameter.val]? = some parameter ∧
          ArgumentRanked p rk node parameter a := by
  obtain ⟨scope, -, -, hsc⟩ := node_scoped H.node
  rw [ht] at hsc
  obtain ⟨-, ⟨hprovs, -⟩, callee, hcallee, hargsc, -⟩ := hsc
  have hf := WrittenTypes.form_at H.node.term H.node.found
  rw [ht] at hf
  have hr := H.node.rule
  have happ := H.node.applies
  have hparts := (parts_at H.context.setting H.spot H.term H.known).1
  have hput := H.put
  rw [ht] at hput
  have hlitrank : ∀ {a : ir.tree.Application} (_ : x.form = .Apply a) {z : ir.tree.Argument}
    (_ : z ∈ a.arguments.val) {k e : Usize} (_ : z.literal = some k)
    (_ : N.literal t a.definition.val k.val = some e), _ := fun ha _ hz _ _ hk he =>
      H.context.literal_rank H.spot H.term H.known ha hz hk he
  obtain ⟨r, hr1, hr2, hr3, -⟩ := H.context.reader H.spot info.level
  generalize info.term = T at hf hr happ
  generalize writtenType _ node.ty = τ at hr
  generalize info.literals = lits at hr hlitrank
  generalize info.body = bd at hr
  generalize info.parts = hyps at hr hparts
  generalize x.form = form at hput hlitrank
  generalize (partsOf ts i).map (N.term s) = places at hput hparts
  cases hput with
  | @apply a _ ps qs hdef hname hput hpi hpt =>
    obtain ⟨rfl, hlits⟩ := put_arguments hput
    subst hpt
    cases hf with
    | @apply _ args providers hargs hprov =>
      have happ := happ _ _ _ _ rfl
      cases hr with
      | @apply _ _ _ _ D ls ms hD hbody hbefore hnd hnd' hlt hpath hlitarg hbelow hgs hgb =>
        unfold applyParts at hparts
        obtain ⟨hargs', hprov'⟩ := ValidRowsApply.filtered hargs (fun b x hbx => hbx.1) hparts
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hprov'
        -- The level of a part in the scope of another level.
        have part_level : ∀ {a : Usize} {L : Meaning.Level} {t' : Meaning.Term} {T : Meaning.Ty},
            PartAt t A N s ts info a ⟨((A s).scope.at info.level).at L, t', T⟩ → ∃ j x c,
              a = N.term s j ∧ ts[j]? = some x ∧ (A s).infos[j]? = some c ∧ c.level = L ∧
                c.term = t' := by
          rintro a L t' T ⟨j, x', c, rfl, hx', hc, hask, -⟩
          refine ⟨j, x', c, rfl, hx', hc, ?_, hask.term.symm⟩
          exact (level_of hask.scope (r := { r with level := L })
            (by show Option.map _ ((A s).scope.at info.level).reader = _; rw [hr1]; rfl)).symm
        refine ⟨?_, callee, hcallee, ?_⟩
        · intro b hb
          obtain ⟨z, hz, ⟨hbz, -⟩, hpart⟩ :=
            WrittenTypes.forall_mem' (ValidRowsApply.both hprov hprov') hb
          obtain ⟨j, x', c, hb', hx', hc, hlev, hterm⟩ := part_level hpart
          obtain ⟨-, implicit, himp, -⟩ := hprovs b hb
          rw [hb']
          have hbelow := hgb z.1 z.2 hz r hr1
          rw [hr2] at hbelow
          refine H.context.bound_below H.spot hx' hc (List.getElem?_eq_some_iff.mp himp).1 ?_ ?_
          · rw [hlev, hbz]
            exact hbelow
          · rw [hterm, hbz]
            exact .application happ hz
        · intro b hb
          obtain ⟨z, hz, ⟨hblit, hbz, -⟩, hpart⟩ := WrittenTypes.forall_mem' hargs' hb
          have hblt := (hargsc b hb).2.2
          have hq := List.getElem?_eq_getElem hblt
          refine ⟨_, hq, ?_⟩
          obtain ⟨hown, hownlev⟩ := H.context.own_level hcallee hq
          obtain ⟨l, hl, hl'⟩ := H.context.ranks.terms _ hown
          rw [hownlev] at hl'
          have hrank := hl'.rank
          simp only at hrank
          have harg := hbelow z.1 z.2.1 z.2.2 hz r hr1
          rw [hr2, ← hbz] at harg
          refine ⟨l, hl, ?_⟩
          cases hlit : b.literal with
          | true =>
            obtain ⟨w, hw, k, hk, hwb, he⟩ := hlits b hb hlit
            obtain ⟨h1, u, hu, hup, hle⟩ := hlitrank rfl hw hk he
            unfold applyLiterals at hu
            obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hu
            simp only at hup hle
            rw [hup, hwb] at hle
            rcases harg with harg | ⟨harg, -⟩
            · exact .inl (H.context.rank_below (n := (R.parameter y.definition.val b.parameter.val).rank + 1)
                h1 (by omega) (by omega))
            · rw [← hblit, hlit] at harg
              cases harg
          | false =>
            obtain ⟨j, x', c, hb', hx', hc, hlev, -⟩ := part_level (hpart hlit)
            have hplace : b.term.val < p.terms.val.length := by
              rw [hb']
              exact place_lt H.context.setting.numbered H.spot (List.getElem?_eq_some_iff.mp hx').1
            have hlevel : (level b.term.val).1 = (ls b.parameter.val).rank + 1 := by
              rw [hb', (H.context.levels.term s ts j c H.spot hc).2, hlev, hbz]
            rcases harg with harg | ⟨-, hpr, hle⟩
            · exact .inl (H.context.rank_below (n := (R.parameter y.definition.val b.parameter.val).rank + 1)
                hplace (by omega) (by omega))
            · refine .inr ⟨H.provider hbody ?_, rfl, ?_⟩
              · intro r' hr'
                rw [hr1] at hr'
                obtain rfl := Option.some.inj hr'
                exact hpr
              · obtain ⟨m, hm, hm'⟩ := H.context.ranks.terms _ hplace
                refine ⟨m, hm, ?_⟩
                rw [hm'.rank, hrank, hlevel]
                have := H.context.mono₁ (show (ls b.parameter.val).rank + 1 ≤
                  (R.parameter y.definition.val b.parameter.val).rank + 1 by omega)
                omega

/-! ## List operators -/

theorem put_each {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {form : ir.tree.Form} {ps : List Usize} {a : Each}
    (h : Put bodies literal found form ps (.Each a)) : ∃ b, bodyOf form = some b := by
  generalize ht : Term.Each a = term at h
  cases h <;> cases ht <;> exact ⟨_, rfl⟩

theorem Here.each (H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info node own)
    {a : Each} (ht : node.term = .Each a) : EachRanked p rk node own a := by
  have K := H.context
  have hput := H.put
  rw [ht] at hput
  obtain ⟨b, hb⟩ := put_each hput
  obtain ⟨g, us, op, list, hg, hus, hterm, hhead, hfind, howned⟩ := put_body hput hb
  obtain rfl := Term.Each.inj hterm
  have hbody := K.setting.tree.body s ts i x info g b us H.spot H.term H.known hg hb hus
  obtain ⟨c, hc, hheights⟩ := hbody.heights
  obtain ⟨hparts, hfirst⟩ := parts_at K.setting H.spot H.term H.known
  obtain ⟨j, x', hj, hx', hcj⟩ := hfirst c hc
  rw [hhead] at hj
  obtain rfl := Option.some.inj hj
  obtain ⟨hyp, hib, ⟨z, l, hz, hl, -⟩, -⟩ := hbody.asked
  obtain ⟨h1, h2⟩ := K.last hus hz hl
  have hlmem : l ∈ (A (.body g b)).infos := List.mem_of_getElem? h2
  obtain ⟨hlow, hhigh⟩ := hbody.layers c hc l hlmem
  obtain ⟨vs, hvs, hvs', hall⟩ := K.variables H.spot
  obtain ⟨ws, -, hws, hall'⟩ := K.variables hus
  rw [hheights] at hall'
  have hplace : (N.term s j).val < p.terms.val.length :=
    place_lt K.setting.numbered H.spot (List.getElem?_eq_some_iff.mp hx').1
  have hn := (K.setting.tree.typed s ts H.spot).node i x info H.term H.known
  have hcomposes := composes_apply hn.composes (form := x.form)
    (by rintro y hy; rw [hy] at hb; cases hb)
  refine ⟨?_, ⟨vs, by rw [H.scope]; exact hvs, ?_⟩, ?_, ?_⟩
  · refine K.below ?_ H.level (.inr ⟨?_, ?_⟩)
    · simp only
      rw [root_of hus]
      exact place_lt K.setting.numbered hus (List.getElem?_eq_some_iff.mp h1).1
    all_goals
      simp only
      rw [root_of hus, (K.levels.term _ us _ l hus h2).2, hbody.levels l hlmem]
    simp only
    omega
  · intro k v hv
    obtain ⟨h, hh, hvl⟩ := nth_left hall hv
    obtain ⟨w, hw, hwl⟩ := ValidRowsLists.nth_of hall' (i := k) (y := h) (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hh).1]
      exact hh)
    exact ⟨w, by simp only [hws]; exact hw, K.same H.spot (List.mem_of_getElem? hh) hvl hwl⟩
  · obtain ⟨m, hm, hm'⟩ := K.ranks.terms _ hplace
    obtain ⟨w, hw, hwl⟩ := ValidRowsLists.nth_of hall' (i := (A s).heights.length) (y := c.1.height)
      (by simp)
    refine ⟨m, w, hm, ?_, ?_⟩
    · rw [H.scope, ← heights_variables K.setting H.spot]
      simp only [hws]
      exact hw
    · rw [(K.levels.term s ts j c.1 H.spot hcj).2] at hm'
      exact K.at_most hm' hwl ⟨_, hplace, by rw [(K.levels.term s ts j c.1 H.spot hcj).2]⟩
        (.inr ⟨rfl, le_rfl⟩)
  · simp only
    split
    · next y =>
      obtain ⟨hfb, rfl⟩ := hfind y rfl
      obtain ⟨scope, k, hnode⟩ := found_node K.setting.numbered H.spot H.term hfb
      refine K.below (List.getElem?_eq_some_iff.mp hnode).1 H.level ?_
      rw [K.levels.element s ts i x info b H.spot H.term H.known hfb]
      refine .inr ⟨rfl, ?_⟩
      simp only
      omega
    · next F o =>
      rw [howned F o rfl] at hparts
      generalize hps : info.parts = ps at hparts
      cases hparts with
      | cons _ hparts =>
        cases hparts with
        | @cons _ h _ _ hpart _ =>
          obtain ⟨-, -, hΓ⟩ := rule_scopes hn.rule h (by rw [hps]; simp)
          obtain ⟨hlt, hlow⟩ := K.part_below H.spot hpart (hΓ hcomposes)
          exact K.below hlt H.level hlow
    · trivial

/-! ## Every term -/

theorem Context.term_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info}
    (hx : ts[i]? = some x) (hi : (A s).infos[i]? = some info) {node : Node}
    (hn : p.terms.val[(N.term s i).val]? = some node) : Ranked p rk (N.term s i) node := by
  obtain ⟨term, hn', hput⟩ := term_node K.setting.numbered hs hx
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨node', hn', -, -, ha⟩ := K.setting.node hs hx hi
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨own, hown, hv⟩ := K.ranks.terms _ (List.getElem?_eq_some_iff.mp hn).1
  rw [(K.levels.term s ts i info hs hi).2] at hv
  have H : Here t p P S R A N M level heights c₁ c₂ rk s ts i x info ⟨N.scope s, x.ty, term⟩ own :=
    ⟨K, hs, hx, hi, rfl, hput, ha, hv⟩
  refine ⟨own, hown, H.parts, ?_⟩
  cases term with
  | Parameter x => exact absurd rfl (ha.notOwn x)
  | Given x => exact absurd rfl (ha.notGiven x)
  | Read l => exact H.read rfl
  | Binder k => exact H.binder rfl
  | Implicit g => exact H.implicit rfl
  | Project a label ds => exact H.project rfl
  | Apply y => exact H.apply rfl
  | Each a => exact H.each rfl
  | Quantity q => exact H.quantity rfl
  | Magnitude m => exact H.magnitude rfl
  | _ => trivial

/-! ## Places of parameters -/

theorem root_some {s : Spot} {e : Usize} (h : N.rootOf t s = some e) :
    ∃ ts, s.terms t = some ts ∧ e = N.root t s := by
  unfold Places.rootOf at h
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ts, hts, rfl⟩

/-- The owner of a parameter, and what it is asked to be below. -/
theorem Context.owner_level (K : Context t p P S R A N M level heights c₁ c₂ rk) {f x : Nat}
    {y : Definition} {b : Parameter} (hy : p.definitions.val[f]? = some y)
    (hb : y.parameters.val[x]? = some b) {o : Usize} (ho : b.owner = some o) : ∃ info : Info,
      o.val < p.terms.val.length ∧ info.layer + 1 < M ∧
      level o.val = (info.level.rank + 1, info.level.layer * M + info.layer) ∧
      level b.given.val = (info.level.rank + 1, info.level.layer * M + (M - 1)) ∧
      info.level.rank < (R.parameter f x).rank ∧
      ∀ m, (S.parameter f x).base.measured = some m → ∀ u ∈ m.units,
        Meaning.UnitBelow P R m.family u info.level.rank := by
  obtain ⟨u, rfl, z, q, ls, hz, hq, -, hp⟩ := parameter_of K.setting.numbered hy hb
  obtain ⟨ts, hts, rfl⟩ := root_some (hp.owner.symm.trans ho)
  obtain ⟨h, info, -, hdem, -, -, hlast, -, hlev, hlt, hM, hl⟩ := K.root hts rfl rfl
  refine ⟨info, hlt, hM, hl, K.levels.owned _ _ y b info hy hb (by rw [ho]; simp) hlast, ?_⟩
  cases hdem with
  | owner _ _ _ hm _ _ hr hu =>
    have := hlev _ rfl
    simp only at this
    rw [← this]
    refine ⟨hr, fun m hm' => ?_⟩
    rw [hm] at hm'
    obtain rfl := Option.some.inj hm'
    exact hu

theorem Context.parameter_scope (K : Context t p P S R A N M level heights c₁ c₂ rk) {d x : Usize}
    {y : Definition} {b : Parameter} (hy : p.definitions.val[d.val]? = some y)
    (hb : y.parameters.val[x.val]? = some b) : ∃ scope, p.scopes.val[y.scope.val]? = some scope ∧
      scopeParameter p scope x = some b := by
  obtain ⟨u, hu, z, q, ls, -, -, hsc, -⟩ := parameter_of K.setting.numbered hy hb
  refine ⟨_, hsc, ?_⟩
  simp only [scopeParameter, hu, hy, Option.bind_eq_bind, Option.bind_some, hb]

theorem Context.own_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {d x : Usize}
    {y : Definition} {b : Parameter} (hy : p.definitions.val[d.val]? = some y)
    (hb : y.parameters.val[x.val]? = some b) {node : Node} (ht : node.term = .Parameter x)
    (hs : node.scope = y.scope) : Ranked p rk b.term node := by
  obtain ⟨hlt, hlev⟩ := K.own_level hy hb
  obtain ⟨own, hown, hv⟩ := K.ranks.terms _ hlt
  rw [hlev] at hv
  have hrank : 2 * c₁ ((R.parameter d.val x.val).rank + 1) ≤ own.rank.val := by
    have := hv.rank
    simp only at this
    omega
  obtain ⟨scope, hscope, hparam⟩ := K.parameter_scope hy hb
  obtain ⟨u, hu, z, q, ls, hz, hq, -, hp⟩ := parameter_of K.setting.numbered hy hb
  obtain rfl := UScalar.eq_of_val_eq hu
  refine ⟨own, hown, by rw [ht]; simp [Specification.parts], ?_⟩
  rw [ht]
  refine ⟨scope, b, by rw [hs]; exact hscope, hparam, ?_, ?_, ?_⟩
  · obtain ⟨-, node', hn', -⟩ := own_tag K.setting hy hb
    refine K.rank_below (List.getElem?_eq_some_iff.mp hn').1 hrank ?_
    cases ho : b.owner with
    | none =>
      rw [K.levels.unowned _ _ y b hy hb ho]
      exact Nat.succ_pos _
    | some o =>
      obtain ⟨info, -, -, -, hg, hr, -⟩ := K.owner_level hy hb ho
      rw [hg]
      exact Nat.add_lt_add_right hr 1
  · intro e he
    obtain ⟨ts, hts, rfl⟩ := root_some (hp.default.symm.trans he)
    obtain ⟨h, info, -, hdem, -, -, -, -, hlev, hlt, -, hl⟩ := K.root hts rfl rfl
    refine K.rank_below hlt hrank ?_
    rw [hl]
    cases hdem with
    | default _ _ _ hr =>
      have := hlev _ rfl
      simp only at this
      rw [← this]
      exact Nat.add_lt_add_right hr 1
  · intro c hc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    rw [hp.predicates.1] at hklt
    have hz' := List.getElem?_eq_getElem hklt
    obtain ⟨-, hcond⟩ := hp.predicates.2 k _ c hz' hk
    obtain ⟨h, info, -, hdem, -, -, -, -, hlev, hlt, hM, hl⟩ :=
      K.root (terms_predicate hz hq hz') rfl rfl
    rw [hcond]
    refine K.below hlt hv ?_
    rw [hl]
    cases hdem with
    | predicate =>
      have := hlev _ rfl
      simp only at this
      rw [← this]
      refine .inr ⟨rfl, ?_⟩
      simp only
      omega

theorem measured_in {Γ : Meaning.Scope} {E : Meaning.Base} {m : Meaning.MeasureType}
    (h : Meaning.BaseIn P Γ E) (hm : E.measured = some m) : Meaning.MeasureIn P Γ m := by
  cases E with
  | measure n => obtain rfl := Option.some.inj hm; exact h
  | range r =>
    cases r with
    | measure n => obtain rfl := Option.some.inj hm; exact h
    | scalar => cases hm
  | _ => cases hm

theorem Context.given_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {d x : Usize}
    {y : Definition} {b : Parameter} (hy : p.definitions.val[d.val]? = some y)
    (hb : y.parameters.val[x.val]? = some b) {node : Node} (ht : node.term = .Given x)
    (hs : node.scope = y.scope) : Ranked p rk b.given node := by
  obtain ⟨-, node', hn', -⟩ := own_tag K.setting hy hb
  obtain ⟨own, hown, hv⟩ := K.ranks.terms _ (List.getElem?_eq_some_iff.mp hn').1
  obtain ⟨scope, hscope, hparam⟩ := K.parameter_scope hy hb
  refine ⟨own, hown, by rw [ht]; simp [Specification.parts], ?_⟩
  rw [ht]
  refine ⟨scope, b, by rw [hs]; exact hscope, hparam, ?_, ?_⟩
  · intro o ho
    obtain ⟨info, hlt, hM, hl, hg, -⟩ := K.owner_level hy hb ho
    rw [hg] at hv
    refine K.below hlt hv (.inr ?_)
    rw [hl]
    exact ⟨rfl, by simp only; omega⟩
  · intro m hm hby u hu
    obtain ⟨D, hD, hw⟩ := written_definition K.setting.written hy
    obtain ⟨q, hq, hwq⟩ := written_parameter hw hb
    have hS : S.parameter d.val x.val = writtenType y.parameters.val.length b.declared :=
      K.setting.writtenSignature.parameter _ _ _ _ hy hb
    have hmeasured : (S.parameter d.val x.val).base.measured =
        some (writtenMeasure y.parameters.val.length m) := by
      rw [hS, WrittenTypes.measured_type, hm]
      rfl
    have htyped := ((K.setting.typed.definitions _ _ hD).parameters _ _ hq)
    obtain ⟨π, ds, hπ⟩ := WrittenTypes.by_one (c := y.parameters.val.length) hby
    obtain ⟨ω, hqm, -⟩ := htyped.fits.owned _ π ds hmeasured hπ
    have howner := hwq.measure
    rw [hm, hqm] at howner
    obtain ⟨-, howner⟩ := howner
    cases ho : b.owner with
    | none =>
      rw [ho] at howner
      exact absurd howner id
    | some o =>
      obtain ⟨info, -, -, -, hg, -, hunits⟩ := K.owner_level hy hb ho
      rw [hg] at hv
      have hin := (measured_in htyped.wellFormed hmeasured).units u.val
        (WrittenTypes.mem_numbers.mpr hu)
      refine K.unit_ranked ((unit_of K.setting.written).mpr hin)
        (hunits _ hmeasured u.val (WrittenTypes.mem_numbers.mpr hu)) ?_
      have := hv.rank
      simp only at this
      omega

/-! ## The element of a `find` -/

theorem Context.element_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info}
    (hx : ts[i]? = some x) (hi : (A s).infos[i]? = some info) {a : Each} {e : Usize}
    {node each : Node} (hea : p.terms.val[(N.term s i).val]? = some each) (ht : each.term = .Each a)
    (hf : a.operator = .Find e) (hsc : node.scope = a.scope) {k : Usize} (hk : node.term = .Binder k)
    (hl : k.val = (variablesOf p (N.scope s)).length) : Ranked p rk e node := by
  obtain ⟨term, hn', hput⟩ := term_node K.setting.numbered hs hx
  rw [hea] at hn'
  obtain rfl := Option.some.inj hn'
  simp only at ht
  subst ht
  obtain ⟨b, hb⟩ := put_each hput
  obtain ⟨g, us, op, list, hg, hus, hterm, hhead, hfind, -⟩ := put_body hput hb
  obtain rfl := Term.Each.inj hterm
  simp only at hf hsc
  obtain ⟨hfb, rfl⟩ := hfind e hf
  have hbody := K.setting.tree.body s ts i x info g b us hs hx hi hg hb hus
  obtain ⟨c, hc, hheights⟩ := hbody.heights
  obtain ⟨hparts, hfirst⟩ := parts_at K.setting hs hx hi
  obtain ⟨j, x', hj, hx', hcj⟩ := hfirst c hc
  obtain ⟨scope, k', hnode⟩ := found_node K.setting.numbered hs hx hfb
  obtain ⟨own, hown, hv⟩ := K.ranks.terms _ (List.getElem?_eq_some_iff.mp hnode).1
  rw [K.levels.element s ts i x info b hs hx hi hfb] at hv
  obtain ⟨ws, -, hws, hall'⟩ := K.variables hus
  rw [hheights] at hall'
  obtain ⟨w, hw, hwl⟩ := ValidRowsLists.nth_of hall' (i := (A s).heights.length) (y := c.1.height)
    (by simp)
  have hn := (K.setting.tree.typed s ts hs).node i x info hx hi
  -- The list is read at the level of the operator.
  have hlist : c.1.level = info.level ∧ c.1.layer < info.layer := by
    generalize hps : info.parts = ps at hparts
    generalize (partsOf ts i).map (N.term s) = places at hparts hj
    cases hparts with
    | nil => cases hj
    | @cons _ h _ _ hpart _ =>
      obtain rfl := Option.some.inj hj
      obtain ⟨-, -, hΓ⟩ := rule_scopes hn.rule h (by rw [hps]; simp)
      have hΓ := hΓ (composes_apply hn.composes (by rintro y hy; rw [hy] at hb; cases hb))
      obtain ⟨j', x₂, c', hplace, hx₂, hc', hask, hlt⟩ := hpart
      obtain ⟨-, rfl⟩ := place_one K.setting.numbered hs hs (List.getElem?_eq_some_iff.mp hx').1
        (List.getElem?_eq_some_iff.mp hx₂).1 (by rw [hplace])
      rw [hcj] at hc'
      obtain rfl := Option.some.inj hc'
      obtain ⟨r, hr, -, hr', -⟩ := K.reader hs info.level
      exact ⟨(level_of hask.scope (by rw [hΓ]; exact hr)).symm.trans hr', hlt⟩
  obtain ⟨hlevel, hlayer⟩ := hlist
  refine ⟨own, hown, by rw [hk]; simp [Specification.parts], ?_⟩
  rw [hk]
  refine ⟨w, ?_, ?_⟩
  · rw [hl, ← heights_variables K.setting hs, hsc, hws]
    exact hw
  · refine K.at_most hwl hv (K.heights_levels _ _ us rfl hus c.1.height (by rw [hheights]; simp)).1
      (.inr ⟨by simp only [Info.height, hlevel], ?_⟩)
    simp only [Info.height, hlevel]
    omega

/-! ## Definitions, implicit parameters and families -/

theorem Context.definition_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {d : Nat}
    {y : Definition} (hy : p.definitions.val[d]? = some y) : DefinitionRanked p rk y := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨hlt, hlev⟩ := K.own_level hy hx
    obtain ⟨l, hl, hl'⟩ := K.ranks.terms _ hlt
    obtain ⟨u, rfl, z, q, ls, -, -, -, hp⟩ := parameter_of K.setting.numbered hy hx
    obtain ⟨k, -, hsc⟩ := hp.scope
    have hheights := K.parameters _ _ y b hy hx
    obtain ⟨vs, hvs, hall⟩ := K.ranks.scopes b.scope.val (List.getElem?_eq_some_iff.mp hsc).1
      (by rw [hheights]; simp only [List.length_singleton]; scalar_tac)
    rw [hheights] at hall
    generalize hvv : vs.val = vl at hall
    cases hall with
    | @cons v _ _ _ hv hnil =>
      cases hnil
      refine ⟨v, l, ?_, hl, ?_⟩
      · unfold variableLevels
        rw [hvs]
        exact hvv
      · rw [hl'.rank, hv.rank, hlev]
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨u, rfl, z, ls, _, _, _, _, hz, hd⟩ := definition_of K.setting.numbered hy
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [hd.providers.1] at hlt
    have hq := List.getElem?_eq_getElem hlt
    obtain ⟨-, hterm⟩ := hd.providers.2 i _ b hq hi
    have hts := terms_provider hz hq
    obtain ⟨h, info, x, hdem, hx, hinfo, -, hterm', hlev, -⟩ := K.root hts rfl rfl
    obtain ⟨D, hD, hw⟩ := written_definition K.setting.written hy
    obtain ⟨⟨g, e⟩, he, hge, -⟩ := nth_left hw.providers hi
    rw [hterm, root_of hts]
    cases hdem with
    | provider hD' hp hr =>
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [he] at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      simp only at hge hterm'
      have := hlev _ rfl
      simp only at this
      have hmem := List.mem_of_getElem? he
      refine K.bound_below hts hx hinfo ?_ ?_ ?_
      · rw [hge, ← WrittenTypes.implicits_length K.setting.written]
        exact ((K.setting.typed.definitions _ _ hD).providers _ hmem).1
      · rw [← this, hge]
        exact hr
      · rw [← hterm', hge]
        exact .definition (List.mem_of_getElem? hD) hmem

theorem Context.implicit_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {g : Usize}
    {y : Implicit} (hy : p.implicits.val[g.val]? = some y) : BoundBelow p rk y.root g := by
  have hlt := (List.getElem?_eq_some_iff.mp hy).1
  have hlt' := hlt
  rw [K.setting.numbered.implicits.1] at hlt'
  have hz := List.getElem?_eq_getElem hlt'
  obtain ⟨-, -, hroot⟩ := K.setting.numbered.implicits.2 g.val _ y hz hy
  have hts := terms_root hz
  obtain ⟨h, info, x, hdem, hx, hinfo, -, hterm', hlev, -⟩ := K.root hts rfl rfl
  rw [hroot, root_of hts]
  cases hdem with
  | root he hr =>
    have := hlev _ rfl
    simp only at this hterm'
    refine K.bound_below hts hx hinfo hlt ?_ ?_
    · rw [← this]
      exact hr
    · rw [← hterm']
      exact .root he

theorem scale_spot {a : Nat × Nat × ir.tree.DefinedScale} (h : a ∈ scaleSpots t) : ∃ z,
    t.definitions.val[a.1]? = some z ∧ z.scales.val[a.2.1]? = some a.2.2 := by
  unfold scaleSpots at h
  obtain ⟨⟨z, f⟩, hz, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨s, i⟩, hs, rfl⟩ := List.mem_map.mp ha
  exact ⟨z, List.mem_zipIdx_iff_getElem?.mp hz, List.mem_zipIdx_iff_getElem?.mp hs⟩

theorem Context.family_ranked (K : Context t p P S R A N M level heights c₁ c₂ rk) {F : Usize}
    {y : Family} (hy : p.families.val[F.val]? = some y) : FamilyRanked rk F y := by
  obtain ⟨rs, hrs, hall⟩ := K.ranks.units F.val y hy
  refine ⟨rs, hrs, fun u unit hu ds hds => ?_⟩
  have hult := (List.getElem?_eq_some_iff.mp hu).1
  obtain ⟨r, hr, hrv⟩ := hall u hult
  refine ⟨r, hr, fun x hx => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hy).1
  rw [K.setting.numbered.families.1] at hlt
  obtain ⟨-, hlen, hunits⟩ := K.setting.numbered.families.2 F.val _ y (List.getElem?_eq_getElem hlt) hy
  rw [hlen] at hult
  have hscale := hunits u _ unit (List.getElem?_eq_getElem hult) hu
  rw [hds] at hscale
  generalize t.families.val[F.val].units.val[u] = a at hscale
  cases hscale with
  | dynamic hmap =>
    have hmem : (x.definition.val, x.term) ∈ ds.val.map (fun x => (x.definition.val, x.term)) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hmap] at hmem
    obtain ⟨a, ha, hax⟩ := List.mem_map.mp hmem
    obtain ⟨ha, hau⟩ := List.mem_filter.mp ha
    simp only [decide_eq_true_eq] at hau
    obtain ⟨z, hz, hs⟩ := scale_spot ha
    obtain ⟨-, hxt⟩ := Prod.mk.inj hax
    obtain ⟨h, info, -, hdem, -, -, -, -, hlev, hlt, -, hl⟩ := K.root (terms_scale hz hs) rfl rfl
    rw [← hxt]
    refine K.rank_below hlt hrv.ge ?_
    rw [hl]
    cases hdem with
    | scale hz' hs' _ _ hr =>
      rw [hz] at hz'
      obtain rfl := Option.some.inj hz'
      rw [hs] at hs'
      obtain rfl := Option.some.inj hs'
      have := hlev _ rfl
      simp only at this
      rw [hau.1, hau.2, this] at hr
      exact Nat.add_lt_add_right hr 1

end Lemma.Proofs.ValidRanking

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- A ranking of the program. By `levels_exist` and `heights_exist`, with the ranks and the layers of
nodes counted off (`counted_off`), so that they are numbers of the program: there are no more of them than
nodes. Ranks of terms are odd, and those of implicit parameters and of units are even: each is right below
the terms that have the next rank. An implicit parameter has its rank in the meaning, plus one, and is
`applied` when every term that binds it is an application (`Meaning.Applied`); a unit has its rank, plus
one. Then every premise
(6.2):
- the parts of a term are below it, by `NodeTyped.layers`, at the same level but in an application;
- a read is of a field below, by `Rule.parameter` and `Rule.result`, and so is the place of a parameter;
- a variable is below by `NodeTyped.binder`; the heights of a body are those of its operator and that of
  its list, and its terms are between the list and the operator, by `BodyTyped`;
- what a projection reads is below, or not above where it may recur: for a row, whose operand has a row
  type, since nothing but a row fits it; and for an implicit parameter that is passed through, in the
  scope of providers, by `Scope.Passes`;
- arguments, providers and units by `Rule.apply`, `Rule.quantity` and `Rule.magnitude`; a literal argument
  by `TypedTree.literal`; a provider is an application where `applied` says so, since it binds;
- predicates are below the place of their parameter, at its level; a default, an owner and a provider
  term are below by `Demand`. The variables of predicates have the rank of the parameter. -/
theorem ranked (h : Setting t p P S R A N) : ∃ rk : Specification.Ranking,
    (∀ (e : Usize) node, p.terms.val[e.val]? = some node → Ranked p rk e node) ∧
    (∀ y ∈ p.definitions.val, DefinitionRanked p rk y) ∧
    (∀ (g : Usize) i, p.implicits.val[g.val]? = some i → BoundBelow p rk i.root g) ∧
    ∀ (F : Usize) y, p.families.val[F.val]? = some y → FamilyRanked rk F y := by
  obtain ⟨M, level, hlevels⟩ := levels_exist h
  obtain ⟨heights, hspots, hparameters⟩ := heights_exist h M
  obtain ⟨c₁, hm₁, hs₁, hc₁⟩ :=
    counted_off ((Finset.range p.terms.val.length).image fun e => (level e).1)
  obtain ⟨c₂, hm₂, hs₂, hc₂⟩ :=
    counted_off ((Finset.range p.terms.val.length).image fun e => (level e).2)
  have hsize : p.terms.val.length ≤ 1048576 := by
    have := h.counted.terms
    simpa [planning.sizes.SIZE] using this
  have hcard : ∀ g : Nat → Nat, ((Finset.range p.terms.val.length).image g).card ≤ 1048576 :=
    fun g => (Finset.card_image_le.trans (by simp)).trans hsize
  have hmax : 2 * 1048576 + 1 ≤ Usize.max := by scalar_tac
  obtain ⟨rk, hrk⟩ := ValidRanking.ranks_exist p P R level heights (c₁ := c₁) (c₂ := c₂)
    (fun a => by have := (hc₁ a).trans (hcard _); omega)
    (fun a => by have := (hc₂ a).trans (hcard _); omega)
  have K : ValidRanking.Context t p P S R A N M level heights c₁ c₂ rk :=
    ⟨h, hlevels, hspots, hparameters, hrk, hm₁, hm₂,
      fun e he b hb => hs₁ _ (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, rfl⟩) b hb,
      fun e he b hb => hs₂ _ (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, rfl⟩) b hb⟩
  refine ⟨rk, fun e node hn => ?_, fun y hy => ?_, fun g i hi => K.implicit_ranked hi,
    fun F y hy => K.family_ranked hy⟩
  · rcases h.cases hn with ⟨s, ts, i, x, info, hs, hx, hi, rfl⟩ |
      ⟨f, x, y, b, hf, hx, hsc, -, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩ |
      ⟨s, ts, i, x, info, a, hs, hx, hi, each, hea, ht, hf, hsc, -, k, hk, hl⟩
    · exact K.term_ranked hs hx hi hn
    · exact K.own_ranked hf hx ht hsc
    · exact K.given_ranked hf hx ht hsc
    · exact K.element_ranked hs hx hi hea ht hf hsc hk hl
  · obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hy
    exact K.definition_ranked hd

end Lemma.Proofs.Valid
