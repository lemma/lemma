module
public import Proofs.Steps.GivenPathRead
public import Proofs.Machine.Order

/-! The paths that a supplied value names, as the rule of its `given` reads them: the instance that
is found for a path (`instKey`), the instances at the paths above a path, the place that the next
part of a path reads, and that a value of the right shape reads every path that the request makes
or may yet make. `Proofs/Machine/NamedProof.lean` follows the paths in the Rust with them. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Link

/-- The key of the instance that is found for a path: the path, or the path above it when it ends
in a label (the instance that has that member). -/
def instKey (K : Key) : Key :=
  match K.getLast? with
  | some (.label _) => K.dropLast
  | _ => K

@[simp] theorem instKey_nil : instKey [] = [] := rfl

@[simp] theorem instKey_label (p : Key) (l : Nat) : instKey (p ++ [.label l]) = p := by
  simp [instKey]

@[simp] theorem instKey_application (p : Key) (n : Nat) :
    instKey (p ++ [.application n]) = p ++ [.application n] := by
  simp [instKey]

@[simp] theorem instKey_position (p : Key) (j : Nat) :
    instKey (p ++ [.position j]) = p ++ [.position j] := by
  simp [instKey]

/-- The key of an instance is its own. -/
theorem instKey_of_instanceAt {c : Ctx} {M : Memo} {K : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M K i rs) : instKey K = K := by
  rcases List.eq_nil_or_concat K with rfl | ⟨p, s, rfl⟩
  · rfl
  · cases s with
    | label l => exact (InstanceAt.not_label (by simpa using h)).elim
    | application n => simp [instKey]
    | position j => simp [instKey]

/-- The instances found for the paths above a path, with the first of the places that it reads. -/
theorem _root_.Lemma.Ir.InstanceAt.above {c : Ctx} {M : Memo} {K : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M K i rs) :
    ∀ P : Key, P <+: K → ∃ i' rs', InstanceAt c M (instKey P) i' rs' ∧ rs' <+: rs := by
  induction h with
  | root hq =>
    intro P hP
    subst hq
    obtain rfl := List.prefix_nil.mp hP
    exact ⟨_, _, .root rfl, List.prefix_refl _⟩
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro P hP
    subst hq
    rcases List.prefix_concat_iff.mp hP with rfl | hP
    · exact ⟨_, _, by simpa using InstanceAt.app hi he hm hp rfl, List.prefix_refl _⟩
    · obtain ⟨i', rs', h1, h2⟩ := ih P hP
      exact ⟨i', rs', h1, h2.trans (List.prefix_append _ _)⟩
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro P hP
    subst hq
    have hq2 : p ++ [Segment.label l, Segment.position (k + 1)] =
        (p ++ [Segment.label l]) ++ [Segment.position (k + 1)] := by simp
    rw [hq2] at hP
    rcases List.prefix_concat_iff.mp hP with rfl | hP
    · refine ⟨r, _, ?_, List.prefix_refl _⟩
      rw [instKey_position, ← hq2]
      exact InstanceAt.row hi hD hmm hm ht hf hp rfl
    · rcases List.prefix_concat_iff.mp hP with rfl | hP
      · exact ⟨i, rs, by simpa using hi, by simp [List.append_assoc]⟩
      · obtain ⟨i', rs', h1, h2⟩ := ih P hP
        exact ⟨i', rs', h1, h2.trans (by simp [List.append_assoc])⟩

/-- The instance at a path that ends in an application: the instance above, and the place of the
application, which is read last. -/
theorem _root_.Lemma.Ir.InstanceAt.inv_app {c : Ctx} {M : Memo} {p : Key} {n : Nat} {j : Instance}
    {rs : List Place} (h : InstanceAt c M (p ++ [.application n]) j rs) :
    ∃ i R l e, InstanceAt c M p i R ∧ c.evidence.application i.definition n = some (l, e) ∧
      M ⟨i.frameOf l, e⟩ = some (.val (.inst j)) ∧ j.path = p ++ [.application n] ∧
      rs = R ++ [⟨i.frameOf l, e⟩] := by
  generalize hq : p ++ [Segment.application n] = q at h
  cases h with
  | root hq' => subst hq'; simp at hq
  | @app _ p' i _ n' l e R hi he hm hp hq' =>
    have h2 := hq.trans hq'
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at h4
    subst h3 h4
    exact ⟨i, R, l, e, hi, he, hm, by rw [hp, hq'], rfl⟩
  | row _ _ _ _ _ _ _ hq' =>
    have := congrArg List.getLast? (hq.trans hq'); simp at this

/-- The instance at a path that ends in a row: the instance above, the place of the list and the
places that the row reads, which are read last. -/
theorem _root_.Lemma.Ir.InstanceAt.inv_row {c : Ctx} {M : Memo} {p : Key} {l j : Nat} {r : Instance}
    {rs : List Place} (h : InstanceAt c M (p ++ [.label l, .position j]) r rs) :
    ∃ i R k D m ts t rt, j = k + 1 ∧ InstanceAt c M p i R ∧
      c.prog.definitions[i.definition]? = some D ∧ D.member l = some m ∧
      M ⟨i.frame l, m.expr⟩ = some (.val (.list ts)) ∧ ts[k]? = some t ∧
      Forces M t rt (.val (.inst r)) ∧ r.path = p ++ [.label l, .position j] ∧
      rs = R ++ [⟨i.frame l, m.expr⟩] ++ rt := by
  generalize hq : p ++ [Segment.label l, Segment.position j] = q at h
  cases h with
  | root hq' => subst hq'; simp at hq
  | app _ _ _ _ hq' =>
    have := congrArg List.getLast? (hq.trans hq'); simp at this
  | @row _ p' i _ l' k D m ts t R rt hi hD hmm hm ht hf hp hq' =>
    have h2 := hq.trans hq'
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h4
    obtain ⟨h4, h5⟩ := h4
    subst h3 h4 h5
    exact ⟨i, R, k, D, m, ts, t, rt, rfl, hi, hD, hmm, hm, ht, hf, by rw [hp, hq'], rfl⟩

/-- An instance found in a memo is found in a memo that has what it has. -/
theorem _root_.Lemma.Ir.InstanceAt.mono {c : Ctx} {M M' : Memo} (hM : M.Le M') {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt c M q i rs) : InstanceAt c M' q i rs :=
  InstanceAt.of_readFrom (h.readFrom.mono hM)

/-- A path that the request makes passes through no row of a list that it does not give. -/
theorem made_not_missing {c : Ctx} {k q' rest : Key} {l j : Nat} (hm : c.PathMade k)
    (hk : k = q' ++ [.label l, .position j] ++ rest) (hr : c.req (q' ++ [.label l]) = none) :
    False := by
  obtain ⟨n, hn, -⟩ := hm _ _ _ _ hk
  rw [hr] at hn
  cases hn

/-! ## What a value of the right shape reads -/

/-- A path that a value of the right shape names, which the request makes or may yet make, is
read, and its reads are among those of the value. -/
theorem readsSup_named {c : Ctx} {M : Memo} {rv y : ReqVal} (hy : ReqVal.Sub y rv) :
    ∀ {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rs : List Place} {o : Outcome}
      {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int},
    ReadsSup c M Φ i l Tm T rv rs o → Shape c i.definition l T rv → y = .amount n fs → f ∈ fs →
    (c.PathMade f.1 ∨ c.PathPending f.1) →
    ∃ o' r, PathRead c M f.1 o' r ∧ ∀ x ∈ r, x ∈ rs := by
  induction hy with
  | refl =>
    intro Φ i l Tm T rs o n fs f h hs hy hf hok
    subst hy
    cases h with
    | wrong hn => exact absurd hs hn
    | amount _ hj _ _ =>
      obtain ⟨o', r, h1, h2⟩ := hj.read_of (List.mem_map_of_mem (f := (·.1)) hf) hok
      exact ⟨o', r, h1, fun x hx => List.mem_append_left _ (h2 x hx)⟩
  | @tail b cc hyb hbc ih =>
    intro Φ i l Tm T rs o n fs f h hs hy hf hok
    cases h with
    | wrong hn => exact absurd hs hn
    | bool => simp [ReqVal.parts] at hbc
    | num => simp [ReqVal.parts] at hbc
    | text => simp [ReqVal.parts] at hbc
    | amount => simp [ReqVal.parts] at hbc
    | ratio => simp [ReqVal.parts] at hbc
    | rowsInst => simp [ReqVal.parts] at hbc
    | rowsRow => simp [ReqVal.parts] at hbc
    | range _ ha hb _ =>
      cases hs with
      | range ha' hb' =>
        simp only [ReqVal.parts, List.mem_cons, List.not_mem_nil, or_false] at hbc
        rcases hbc with rfl | rfl
        · obtain ⟨o', r, h1, h2⟩ := ih ha ha' hy hf hok
          exact ⟨o', r, h1, fun x hx => List.mem_append_left _ (h2 x hx)⟩
        · obtain ⟨o', r, h1, h2⟩ := ih hb hb' hy hf hok
          exact ⟨o', r, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
    | list _ hi _ =>
      cases hs with
      | list _ hi' =>
        simp only [ReqVal.parts] at hbc
        obtain ⟨rs', o1, hx', hsub'⟩ := hi.reads_mem hbc
        obtain ⟨o', r, h1, h2⟩ := ih hx' (hi' _ hbc) hy hf hok
        exact ⟨o', r, h1, fun x hx => hsub' x (h2 x hx)⟩

/-! ## The places read on the paths of a value -/

/-- The places read on a path that a supplied value names, as the caller of the rule knows them:
those read to find the instance at a path that the request makes, those read to find the instance
before the first list that may yet be given, and none on any other path. -/
def KnownLen (c : Ctx) (M : Memo) (k : Key) (n : Nat) : Prop :=
  (c.PathMade k ∧ ∃ i r, InstanceAt c M k i r ∧ n = r.length) ∨
  (∃ q' l j rest i r, k = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
    c.req (q' ++ [.label l]) = none ∧ c.PathPending k ∧ InstanceAt c M q' i r ∧ n = r.length) ∨
  n = 0

theorem KnownLen.mono {c : Ctx} {M M' : Memo} (hM : M.Le M') {k : Key} {n : Nat}
    (h : KnownLen c M k n) : KnownLen c M' k n := by
  rcases h with ⟨hm, i, r, h, hn⟩ | ⟨q', l, j, rest, i, r, hk, hm, hr, hp, h, hn⟩ | h
  · exact .inl ⟨hm, i, r, h.mono hM, hn⟩
  · exact .inr (.inl ⟨q', l, j, rest, i, r, hk, hm, hr, hp, h.mono hM, hn⟩)
  · exact .inr (.inr h)

theorem _root_.Lemma.Ir.PathRead.knownLen_le {c : Ctx} {M : Memo} {k : Key} {o : Outcome} {r : List Place}
    (h : PathRead c M k o r) {n : Nat} (hn : KnownLen c M k n) : n ≤ r.length := by
  cases h with
  | inst h hm =>
    rcases hn with ⟨-, i, r', h', rfl⟩ | ⟨q', l, j, rest, i, r', hk, -, hr, -, -, -⟩ | rfl
    · rw [(h.fun h').2]
    · exact (made_not_missing hm hk hr).elim
    · omega
  | missing hi hm hD hmm hg hb hr hq h' =>
    rcases hn with ⟨hmk, -⟩ | ⟨q', l, j, rest, i, r', hk, hm', hr', -, h'', rfl⟩ | rfl
    · exact (made_not_missing hmk hq hr).elim
    · obtain ⟨rfl, -, -⟩ := gv_pending_unique (hq.symm.trans hk) hm hm' hr hr'
      rw [(hi.fun h'').2]
      simp
    · omega

theorem _root_.Lemma.Ir.PathsReadW.knownLen_le {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rj : List Place} (h : PathsReadW c M w ks os rj) :
    ∀ {ns : List Nat}, List.Forall₂ (KnownLen c M) ks ns → ns.sum ≤ rj.length := by
  induction h with
  | nil =>
    intro ns hns
    cases hns
    simp
  | read hok hp hr ih =>
    intro ns hns
    cases hns with
    | cons h1 h2 =>
      have := hp.knownLen_le h1
      have := ih h2
      simp only [List.sum_cons, List.length_append]
      omega
  | wrong hw hr ih =>
    intro ns hns
    cases hns with
    | cons h1 h2 =>
      have := ih h2
      rcases h1 with ⟨hm, -⟩ | ⟨_, _, _, _, _, _, -, -, -, hp, -, -⟩ | rfl
      · exact absurd (Or.inl hm) hw
      · exact absurd (Or.inr hp) hw
      · simpa using this

theorem forall₂_append_left {α β : Type} {R : α → β → Prop} {a b : List α} {ns : List β}
    (h : List.Forall₂ R (a ++ b) ns) :
    ∃ n1 n2, ns = n1 ++ n2 ∧ List.Forall₂ R a n1 ∧ List.Forall₂ R b n2 := by
  induction a generalizing ns with
  | nil => exact ⟨[], ns, rfl, .nil, h⟩
  | cons x a ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨n1, n2, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: n1, n2, rfl, .cons h1 h3, h4⟩

/-- The places read on the paths of an amount are among the places that it reads. -/
theorem readsSup_amountPaths {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : Shape c i.definition l T rv) {ns : List Nat}
    (hns : List.Forall₂ (KnownLen c M) (amountPaths rv) ns) : ns.sum ≤ rs.length := by
  cases h with
  | wrong hn => exact absurd hs hn
  | amount _ hj _ _ =>
    have := hj.knownLen_le hns
    simp only [List.length_append]
    omega
  | bool => cases hns; simp
  | num => cases hns; simp
  | text => cases hns; simp
  | ratio => cases hns; simp
  | range => cases hns; simp
  | list => cases hns; simp
  | rowsInst => cases hns; simp
  | rowsRow => cases hns; simp

/-- The places read on the paths of an item are among the places that it reads. -/
theorem readsSup_itemPaths {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : Shape c i.definition l T rv) {ns : List Nat}
    (hns : List.Forall₂ (KnownLen c M) (itemPaths rv) ns) : ns.sum ≤ rs.length := by
  cases h with
  | wrong hn => exact absurd hs hn
  | range _ ha hb _ =>
    cases hs with
    | range ha' hb' =>
      obtain ⟨n1, n2, rfl, h1, h2⟩ := forall₂_append_left hns
      have := readsSup_amountPaths ha ha' h1
      have := readsSup_amountPaths hb hb' h2
      simp only [List.sum_append, List.length_append]
      omega
  | amount h1 h2 h3 h4 => exact readsSup_amountPaths (.amount h1 h2 h3 h4) hs hns
  | bool => cases hns; simp
  | num => cases hns; simp
  | text => cases hns; simp
  | ratio => cases hns; simp
  | list => cases hns; simp
  | rowsInst => cases hns; simp
  | rowsRow => cases hns; simp

theorem readsItems_itemPaths {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os)
    (hs : ∀ x ∈ items, Shape c i.definition l (.elem e) x) {ns : List Nat}
    (hns : List.Forall₂ (KnownLen c M) (items.flatMap itemPaths) ns) : ns.sum ≤ rs.length := by
  induction items generalizing rs os ns with
  | nil => cases h; cases hns; simp
  | cons x xs ih =>
    cases h with
    | cons hx hr =>
      rw [List.flatMap_cons] at hns
      obtain ⟨n1, n2, rfl, h1, h2⟩ := forall₂_append_left hns
      have := readsSup_itemPaths hx (hs x (by simp)) h1
      have := ih hr (fun y hy => hs y (by simp [hy])) h2
      simp only [List.sum_append, List.length_append]
      omega

/-- The places read on the paths that a value of the right shape names are among the places that
it reads, each path as often as a unit names it. -/
theorem readsSup_pathsRead {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : Shape c i.definition l T rv) {ns : List Nat}
    (hns : List.Forall₂ (KnownLen c M) rv.pathsRead ns) : ns.sum ≤ rs.length := by
  cases rv with
  | list items =>
    cases h with
    | wrong hn => exact absurd hs hn
    | list _ hi _ =>
      cases hs with
      | list _ hi' => exact readsItems_itemPaths hi hi' hns
  | bool b => exact readsSup_itemPaths h hs hns
  | num q => exact readsSup_itemPaths h hs hns
  | text s => exact readsSup_itemPaths h hs hns
  | amount n fs => exact readsSup_itemPaths h hs hns
  | ratio n u => exact readsSup_itemPaths h hs hns
  | range a b => exact readsSup_itemPaths h hs hns
  | rows n => exact readsSup_itemPaths h hs hns

end Lemma.Machine
