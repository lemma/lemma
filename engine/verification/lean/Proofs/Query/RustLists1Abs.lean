module

public import Proofs.Query.RustSearch
public import Proofs.Query.RustSearchJunction

/-! The abstract side of `junction` of
`astep/lists.rs`, the scan of `and`, `or`, `any` and `all` over distinct places.

- `jScan b R ps`: the places that the scan looks at, each while every earlier one may be another
  outcome than the absorbing boolean (the Rust's `reps`). `jout_scan`: the runs of the junction over
  `ps` are those over `jScan b R ps`, when the records of the places looked at are exact.
- `JRust w b R sc n`: what the Rust joins over the places looked at `sc`, as a set of outcomes: the
  absorbing boolean when a place read may be it, and, when every place may be another outcome, the
  other boolean when every place may be a value that is not the absorbing one, and the violations
  that the places may have.
- `jrust_exact`: a rep exact for the closure of a set joined with `JRust` is exact for the closure
  of the set joined with the outcomes of the junction (`JOut`): the violations differ, but each has
  one of its class in the other (`exact_transfer`).
- `violationRep_exact`: `violation_rep` is exact for the closure of the violations of a place that
  may have one. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World} {b : Bool}

/-! ## The places looked at -/

/-- The places that the scan of `junction` looks at (its `reps`): each while every earlier one may
be another outcome than the absorbing boolean. -/
def jScan (b : Bool) (R : Place → ARec) : List Place → List Place
  | [] => []
  | ρ :: ps => ρ :: (if (R ρ).rep.mayNot b then jScan b R ps else [])

theorem jScan_prefix (b : Bool) (R : Place → ARec) : ∀ ps : List Place, jScan b R ps <+: ps
  | [] => List.prefix_refl _
  | ρ :: ps => by
    simp only [jScan]
    split
    · exact (List.prefix_cons_inj ρ).mpr (jScan_prefix b R ps)
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

theorem jScan_length_le (b : Bool) (R : Place → ARec) (ps : List Place) :
    (jScan b R ps).length ≤ ps.length :=
  (jScan_prefix b R ps).length_le

theorem jScan_nodup {b : Bool} {R : Place → ARec} {ps : List Place} (h : ps.Nodup) :
    (jScan b R ps).Nodup :=
  (jScan_prefix b R ps).sublist.nodup h

/-- A scan as long as the list is the list. -/
theorem jScan_full {b : Bool} {R : Place → ARec} {ps : List Place}
    (h : (jScan b R ps).length = ps.length) : jScan b R ps = ps :=
  (jScan_prefix b R ps).eq_of_length h

/-- When every place looked at may be another outcome, the scan is the list. -/
theorem jScan_all {b : Bool} {R : Place → ARec} : ∀ {ps : List Place},
    (∀ ρ ∈ jScan b R ps, (R ρ).rep.mayNot b = true) → jScan b R ps = ps
  | [], _ => rfl
  | ρ :: ps, h => by
    have h0 : (R ρ).rep.mayNot b = true := h ρ (by simp [jScan])
    have ih := jScan_all (ps := ps) (b := b) (R := R) (fun r hr => h r (by simp [jScan, h0, hr]))
    simp [jScan, h0, ih]

theorem gj_scan {R : Place → ARec} {M : Memo} : ∀ {ps rs : List Place} {os : List Outcome},
    GetJunction M b ps rs os → Valid w M rs → (∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) →
    GetJunction M b (jScan b R ps) rs os
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .hit h hd, _, _ => by
    simp only [jScan]
    exact .hit h hd
  | _ :: ps, _, _, .next (π := π) h hd hr, hv, hA => by
    have hπ := hA π (by simp [jScan])
    have hn : (R π).rep.mayNot b = true := (rep_mayNot hπ b).mpr ⟨_, hv π List.mem_cons_self _ h, hd⟩
    simp only [jScan, hn, ↓reduceIte]
    exact .next h hd (gj_scan hr (valid_tail hv) (fun r hr' => hA r (by simp [jScan, hn, hr'])))

theorem gj_unscan {R : Place → ARec} {M : Memo} : ∀ {ps rs : List Place} {os : List Outcome},
    GetJunction M b (jScan b R ps) rs os → Valid w M rs →
    (∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) → GetJunction M b ps rs os
  | [], _, _, h, _, _ => by
    simp only [jScan] at h
    exact h
  | π :: ps, rs, os, h, hv, hA => by
    have hπ := hA π (by simp [jScan])
    by_cases hn : (R π).rep.mayNot b = true
    · simp only [jScan, hn, ↓reduceIte] at h hA
      cases h with
      | hit h hd => exact .hit h hd
      | next h hd hr =>
        exact .next h hd (gj_unscan hr (valid_tail hv) (fun r hr' => hA r (List.mem_cons_of_mem _ hr')))
    · simp only [jScan, hn, Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | hit h hd => exact .hit h hd
      | next h hd hr =>
        exact absurd ((rep_mayNot hπ b).mpr ⟨_, hv π List.mem_cons_self _ h, hd⟩) hn

/-- **The runs over the places looked at**: a junction over `ps` has the runs of the junction over
the places that the scan looks at. -/
theorem jout_scan {R : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) (o : Outcome) :
    JOut w b ps o ↔ JOut w b (jScan b R ps) o := by
  constructor
  · rintro ⟨M, rs, os, hj, hv, ho⟩
    exact ⟨M, rs, os, gj_scan hj hv hA, hv, ho⟩
  · rintro ⟨M, rs, os, hj, hv, ho⟩
    exact ⟨M, rs, os, gj_unscan hj hv hA, hv, ho⟩

/-- The places read by the runs over `ps` are those of the runs over the places looked at. -/
theorem jread_scan {R : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) (ρ : Place) :
    (∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ∃ M rs os, GetJunction M b (jScan b R ps) rs os ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨M, rs, os, hj, hv, hr⟩
    exact ⟨M, rs, os, gj_scan hj hv hA, hv, hr⟩
  · rintro ⟨M, rs, os, hj, hv, hr⟩
    exact ⟨M, rs, os, gj_unscan hj hv hA, hv, hr⟩

theorem junctionReads_le : ∀ rs : List ARep, junctionReads b rs ≤ rs.length
  | [] => by simp [junctionReads]
  | r :: rs => by
    have := junctionReads_le rs
    simp only [junctionReads, List.length_cons]
    split
    · split <;> omega
    · omega

theorem junctionCompletes_all : ∀ rs : List ARep, (∀ r ∈ rs, r.mayNot b = true) →
    junctionCompletes b rs = true
  | [], _ => by simp [junctionCompletes]
  | r :: rs, h => by
    simp [junctionCompletes, h r List.mem_cons_self,
      junctionCompletes_all rs (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem junctionReads_all : ∀ rs : List ARep, (∀ r ∈ rs, r.mayNot b = true) →
    junctionReads b rs = rs.length
  | [], _ => by simp [junctionReads]
  | r :: rs, h => by
    have hc := junctionCompletes_all (b := b) (r :: rs) h
    simp only [junctionReads, hc, ↓reduceIte, h r List.mem_cons_self, List.length_cons,
      junctionReads_all rs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- Reads as many as the places are: every place but the last may be another outcome, and the
junction completes. -/
theorem junctionReads_full : ∀ rs : List ARep, junctionReads b rs = rs.length →
    ∀ (i : Nat) r, i + 1 < rs.length → rs[i]? = some r → r.mayNot b = true
  | [], _ => fun i r hi => by simp at hi
  | r :: rs, h => by
    intro i r' hi hr'
    have hle := junctionReads_le (b := b) rs
    unfold junctionReads at h
    split_ifs at h with h1 h2
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
        subst hr'
        exact h2
      | succ i =>
        exact junctionReads_full rs (by simp at h; omega) i r' (by simp at hi; omega)
          (by simpa using hr')
    · simp only [List.length_cons] at h hi
      omega

/-! ## What the Rust joins -/

/-- What `junction` of `astep/lists.rs` joins over the places looked at `sc` of a junction over `n`
places, as a set of outcomes: the absorbing boolean when a place read may be it; and, when every
place may be another outcome (then `sc` is every place), the other boolean when every place may be
a value that is not the absorbing one (`may_other_value`, `otherValue`), and the violations that
the places may have (`violation_rep`). -/
def JRust (w : Late.World) (b : Bool) (R : Place → ARec) (sc : List Place) (n : Nat) (o : Outcome) :
    Prop :=
  (o = .val (.bool b) ∧ ∃ k ρ, k < junctionReads b (sc.map fun ρ => (R ρ).rep) ∧ sc[k]? = some ρ ∧
      (R ρ).rep.mayBool b = true) ∨
  (sc.length = n ∧ (∀ ρ ∈ sc, (R ρ).rep.mayNot b = true) ∧
    ((o = .val (.bool (!b)) ∧ ∀ ρ ∈ sc, otherValue b (R ρ).rep = true) ∨
      (∃ ρ ∈ sc, Late.MayOut w ρ o ∧ o.NoValue)))

theorem f2_of_mem {R : Place → ARec} : ∀ {sc : List Place}, (∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ)) →
    List.Forall₂ (Late.ARec.Rep w) sc (sc.map R)
  | [], _ => .nil
  | ρ :: rest, h =>
    .cons (h ρ List.mem_cons_self) (f2_of_mem (sc := rest) fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem map_rep (R : Place → ARec) (sc : List Place) :
    (sc.map R).map (·.rep) = sc.map fun ρ => (R ρ).rep := by
  simp [List.map_map, Function.comp_def]

/-- The absorbing boolean of the runs, by the places looked at. -/
theorem hit_scan {R : Place → ARec} {sc : List Place} (hnd : sc.Nodup)
    (hA : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ)) :
    JOut w b sc (.val (.bool b)) ↔ ∃ k ρ, k < junctionReads b (sc.map fun ρ => (R ρ).rep) ∧
      sc[k]? = some ρ ∧ (R ρ).rep.mayBool b = true := by
  rw [hit_iff b hnd (f2_of_mem hA), map_rep]
  constructor
  · rintro ⟨k, a, hk, ha, hb⟩
    obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, sc[k]? = some ρ ∧ R ρ = a := by
      rw [List.getElem?_map] at ha
      cases h : sc[k]? with
      | none => rw [h] at ha; cases ha
      | some ρ => rw [h] at ha; exact ⟨ρ, rfl, Option.some.inj ha⟩
    exact ⟨k, ρ, hk, hρ, hb⟩
  · rintro ⟨k, ρ, hk, hρ, hb⟩
    exact ⟨k, R ρ, hk, by rw [List.getElem?_map, hρ]; rfl, hb⟩

/-- A place that may be a value that is not the absorbing boolean, by its rep. -/
theorem otherValue_iff {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) :
    otherValue b a.rep = true ↔ ∃ v, Late.MayOut w ρ (.val v) ∧ (Outcome.val v).IsBool b = false := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨o, ho, hp⟩ := h.top.mp ⟨p, hr⟩
    simp only [otherValue, true_iff]
    refine ⟨.bool (!b), Late.MayOut.free ho hp (fun v hv => by cases hv; exact rigid_bool _), ?_⟩
    cases b <;> rfl
  · rw [← hr]
    exact rep_otherValue h (fun p hp => by rw [hr] at hp; cases hp) b
  · rw [← hr]
    exact rep_otherValue h (fun p hp => by rw [hr] at hp; cases hp) b

/-- A place may be another outcome than the absorbing boolean, with no `present` source. -/
theorem mayNot_notPresent {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (hn : a.rep.mayNot b = true) :
    ∃ y, Late.MayOut w ρ y ∧ y.IsBool b = false ∧ ¬ y.HasPresent := by
  by_cases ht : ∃ p, a.rep = .top p
  · obtain ⟨o, ho, hp⟩ := h.top.mp ht
    refine ⟨.val (.bool (!b)), Late.MayOut.free ho hp (fun v hv => by cases hv; exact rigid_bool _),
      by cases b <;> rfl, val_not_present _⟩
  · obtain ⟨y, hy, hyb⟩ := (rep_mayNot h b).mp hn
    exact ⟨y, hy, hyb, fun hp => ht (h.top.mpr ⟨y, hy, hp⟩)⟩

theorem not_present_of_combined {os : List Outcome} {o : Outcome}
    (ho : Outcome.combined os = some o) (hn : ∀ x ∈ os, ¬ x.HasPresent) : ¬ o.HasPresent := by
  rintro ⟨s, hs, hsp⟩
  obtain ⟨x, hx, hsx⟩ := (combined_src ho).mp hs
  exact hn x hx ⟨s, hsx, hsp⟩

/-- **The classes of `JRust` and of the junction**: every outcome of either has one of its class in
the other, over the places looked at, when their records are exact. -/
theorem jrust_cover {R : Place → ARec} {ps : List Place} (hnd : ps.Nodup)
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) :
    (∀ o, JRust w b R (jScan b R ps) ps.length o → ∃ o', JOut w b ps o' ∧ WCov o o') ∧
      (∀ o, JOut w b ps o → ∃ o', JRust w b R (jScan b R ps) ps.length o' ∧ WCov o o') := by
  have hsnd := jScan_nodup (b := b) (R := R) hnd
  have hJ := jout_scan (w := w) hA
  set sc := jScan b R ps with hsc
  -- every place looked at may be another outcome: the scan is the list
  have hfull : (∀ ρ ∈ sc, (R ρ).rep.mayNot b = true) → sc = ps := fun h => jScan_all h
  constructor
  · rintro o (⟨rfl, hk⟩ | ⟨hlen, hall, ⟨rfl, hov⟩ | ⟨ρ₀, hρ₀, hx, hxn⟩⟩)
    · exact ⟨_, (hJ _).mpr ((hit_scan hsnd hA).mpr hk), .same⟩
    · refine ⟨_, (hJ _).mpr (other_iff.mpr fun ρ hρ => (otherValue_iff (hA ρ hρ)).mp (hov ρ hρ)),
        .same⟩
    · have hne : ∀ ρ ∈ sc, ∃ x, Late.MayOut w ρ x ∧ x.IsBool b = false :=
        fun ρ hρ => (rep_mayNot (hA ρ hρ) b).mp (hall ρ hρ)
      by_cases hp : o.HasPresent
      · obtain ⟨o', ho', hp'⟩ := (violation_iff (w := w) (b := b) (ps := sc) Outcome.HasPresent
          (fun os o ho => ⟨fun ⟨s, hs, hp⟩ => by
            obtain ⟨y, hy, hsy⟩ := (combined_src ho).mp hs
            exact ⟨y, hy, s, hsy, hp⟩, fun ⟨y, hy, s, hsy, hp⟩ =>
              ⟨s, (combined_src ho).mpr ⟨y, hy, hsy⟩, hp⟩⟩)
          (fun _ h => present_noValue h)).mpr ⟨hne, ρ₀, hρ₀, o, hx, hp⟩
        exact ⟨o', (hJ _).mpr ho', .present (Or.inl hxn) hp'⟩
      · -- a run with no `present` source: `o` at `ρ₀`, at every other place another outcome
        -- with none
        have hgood : ∀ r ∈ sc, ∃ y, Late.MayOut w r y ∧ y.IsBool b = false ∧ ¬ y.HasPresent :=
          fun r hr => mayNot_notPresent (hA r hr) (hall r hr)
        let ch : Place → Outcome := fun r =>
          if r = ρ₀ then o else
            if h : ∃ y, Late.MayOut w r y ∧ y.IsBool b = false ∧ ¬ y.HasPresent then h.choose else o
        have hch : ∀ r ∈ sc, Late.MayOut w r (ch r) ∧ (ch r).IsBool b = false ∧ ¬ (ch r).HasPresent := by
          intro r hr
          by_cases h1 : r = ρ₀
          · subst h1
            simp only [ch, ↓reduceIte]
            exact ⟨hx, noValue_isBool hxn b, hp⟩
          · simp only [ch, h1, ↓reduceIte]
            rw [dite_eq_left_of_eq_true (eq_true (hgood r hr))]
            exact (hgood r hr).choose_spec
        have h0 : ch ρ₀ = o := by simp [ch]
        have hnv : ¬ (sc.map ch).all Outcome.IsVal = true := by
          intro hall'
          have := List.all_eq_true.mp hall' o (List.mem_map.mpr ⟨ρ₀, hρ₀, h0⟩)
          cases o with
          | val v => exact hxn v rfl
          | violation => simp [Outcome.IsVal] at this
        obtain ⟨o', ho', hon', -⟩ := combined_some hnv
        have hnp : ¬ o'.HasPresent := not_present_of_combined ho' (by
          intro y hy
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
          exact (hch r hr).2.2)
        refine ⟨o', (hJ _).mpr ((full_iff (not_bool_noValue hon' b)).mpr
          ⟨ch, fun r hr => ⟨(hch r hr).1, (hch r hr).2.1⟩, ?_⟩), .final hxn hp hon' hnp⟩
        rw [junction_full (any_false_map (fun r hr => (hch r hr).2.1)),
          ite_eq_right_of_eq_false _ _ (eq_false hnv)]
        exact ho'
  · intro o ho
    have ho' := (hJ o).mp ho
    by_cases hb : o = .val (.bool b)
    · subst hb
      exact ⟨_, Or.inl ⟨rfl, (hit_scan hsnd hA).mp ho'⟩, .same⟩
    · obtain ⟨ch, hch, hj⟩ := (full_iff hb).mp ho'
      have hall : ∀ ρ ∈ sc, (R ρ).rep.mayNot b = true :=
        fun ρ hρ => (rep_mayNot (hA ρ hρ) b).mpr ⟨ch ρ, hch ρ hρ⟩
      have hlen : sc.length = ps.length := by rw [hfull hall]
      rw [junction_full (any_false_map (fun ρ hρ => (hch ρ hρ).2))] at hj
      split_ifs at hj with hv
      · cases hj
        refine ⟨_, Or.inr ⟨hlen, hall, Or.inl ⟨rfl, fun ρ hρ => (otherValue_iff (hA ρ hρ)).mpr ?_⟩⟩,
          .same⟩
        have := List.all_eq_true.mp hv (ch ρ) (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
        cases hc : ch ρ with
        | val v => exact ⟨v, hc ▸ (hch ρ hρ).1, hc ▸ (hch ρ hρ).2⟩
        | violation => rw [hc] at this; simp [Outcome.IsVal] at this
      · have hon := (combined_noValue hj).1
        by_cases hp : o.HasPresent
        · obtain ⟨s, hs, hsp⟩ := hp
          obtain ⟨y, hy, hsy⟩ := (combined_src hj).mp hs
          obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hy
          have hyp : (ch ρ).HasPresent := ⟨s, hsy, hsp⟩
          exact ⟨ch ρ, Or.inr ⟨hlen, hall, Or.inr ⟨ρ, hρ, (hch ρ hρ).1, present_noValue hyp⟩⟩,
            .present (Or.inl hon) hyp⟩
        · obtain ⟨y, hy, hyn⟩ := (combined_noValue hj).2
          obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hy
          have hyp : ¬ (ch ρ).HasPresent := fun ⟨s, hs, hsp⟩ =>
            hp ⟨s, (combined_src hj).mpr ⟨ch ρ, hy, hs⟩, hsp⟩
          exact ⟨ch ρ, Or.inr ⟨hlen, hall, Or.inr ⟨ρ, hρ, (hch ρ hρ).1, hyn⟩⟩,
            .final hon hp hyn hyp⟩

/-- **`junction` is exact**: a rep exact for the closure of a set joined with what the Rust joins
is exact for the closure of the set joined with the outcomes of the junction. -/
theorem jrust_exact {R : Place → ARec} {ps : List Place} (hnd : ps.Nodup)
    (hA : ∀ ρ ∈ jScan b R ps, Late.ARec.Rep w ρ (R ρ)) {T : Outcome → Prop} {a : ARep}
    (h : Exact (Clo (Union T (JRust w b R (jScan b R ps) ps.length))) a) :
    Exact (Clo (Union T (JOut w b ps))) a := by
  obtain ⟨h1, h2⟩ := jrust_cover hnd hA
  refine exact_transfer h ?_ ?_
  · rintro o (ho | ho)
    · exact ⟨o, Or.inl ho, .same⟩
    · obtain ⟨o', ho', hc⟩ := h1 o ho
      exact ⟨o', Or.inr ho', hc⟩
  · rintro o (ho | ho)
    · exact ⟨o, Or.inl ho, .same⟩
    · obtain ⟨o', ho', hc⟩ := h2 o ho
      exact ⟨o', Or.inr ho', hc⟩

/-! ## The violations of a place -/

/-- The violations that a place may have. -/
def ViolOut (w : Late.World) (ρ : Place) (o : Outcome) : Prop := Late.MayOut w ρ o ∧ o.NoValue

theorem rv_of_noValue {o : Outcome} (h : o.NoValue) : RV o := fun v hv => absurd hv (h v)

/-- **`violation_rep`**: `Top` for a place that is `Top`, else a final violation, is exact for the
closure of the violations of a place that may have one. -/
theorem violationRep_exact {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a)
    (hv : a.rep.mayViolation = true) :
    Exact (Clo (ViolOut w ρ)) (if a.rep.isTop then topR else .plain true AParts.empty) := by
  by_cases ht : a.rep.isTop = true
  · simp only [ht, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, a.rep = .top p := by
      rcases hr : a.rep with p | r | ⟨f, p⟩ <;> rw [hr] at ht <;> simp [ARep.isTop] at ht
      exact ⟨p, rfl⟩
    obtain ⟨o, ho, hpo⟩ := h.top.mp ⟨p, hp⟩
    have hs : Spread (ViolOut w ρ) := Or.inl ⟨o, ⟨ho, present_noValue hpo⟩, hpo⟩
    refine exact_congr (fun x => ?_) topR_exact
    constructor
    · rintro (hx | ⟨-, hx⟩)
      · exact Or.inr ⟨hs, hx⟩
      · exact Or.inr ⟨hs, hx⟩
    · rintro (hx | ⟨-, hx⟩)
      · exact Or.inr ⟨Or.inl ⟨presentOut, presentOut_rv, presentOut_has⟩, rv_of_noValue hx.2⟩
      · exact Or.inr ⟨Or.inl ⟨presentOut, presentOut_rv, presentOut_has⟩, hx⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    have hnt : ¬ ∃ p, a.rep = .top p := by
      rintro ⟨p, hp⟩
      rw [hp] at ht
      exact ht rfl
    obtain ⟨y, hy, hyn⟩ := (rep_mayViolation h).mp hv
    have hyp : ¬ y.HasPresent := fun hp => hnt (h.top.mpr ⟨y, hy, hp⟩)
    have hof : ofOutcome y = .plain true AParts.empty := by
      cases y with
      | val v => exact absurd rfl (hyn v)
      | violation => simp [ofOutcome, hyp]
    have he := exact_clo (hof ▸ ofOutcome_exact y)
    refine exact_transfer he ?_ ?_
    · intro o ho
      rw [ho]
      exact ⟨y, ⟨hy, hyn⟩, .same⟩
    · rintro o ⟨ho, hon⟩
      have hop : ¬ o.HasPresent := fun hp => hnt (h.top.mpr ⟨o, ho, hp⟩)
      exact ⟨y, rfl, .final hon hop hyn hyp⟩

end AbsStep

end Lemma.Ir
