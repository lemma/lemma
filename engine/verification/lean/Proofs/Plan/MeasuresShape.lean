module
public import Proofs.Plan.MeasuresShapeKeyOk

/-! `shape_ok` and `program_root_ok` decide `Program.ShapeOk` and `P.root < P.definitions.length`
(package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {l : List α} {m : List β} (f : α → γ)
    (g : β → γ) (h : List.Forall₂ R l m) (hfg : ∀ a b, R a b → f a = g b) :
    l.map f = m.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hfg _ _ hr, ih]

theorem forall₂_forall_iff {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {Q : α → Prop} {Q' : β → Prop} (hQ : ∀ a b, R a b → (Q a ↔ Q' b)) :
    (∀ (i : Nat) (a : α), l[i]? = some a → Q a) ↔ ∀ b ∈ m, Q' b := by
  constructor
  · intro H b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨a, ha, hab⟩ := meas_forall₂_getElem? h i _ (List.getElem?_eq_getElem hi)
    exact (hQ a _ hab).mp (H i a ha)
  · intro H i a ha
    obtain ⟨b, hb, hab⟩ := meas_forall₂_getElem?' h i a ha
    exact (hQ a b hab).mpr (H b (List.mem_of_getElem? hb))

theorem shape_ok_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P) (d : Usize) :
    plan.measures.shape_ok rp d ⦃ b =>
      b = true ↔ ∀ D, P.definitions[d.val]? = some D → P.ShapeOk D ⦄ := by
  have hlen : rp.definitions.val.length = P.definitions.length := hrep.1.length_eq
  have hmlen : rp.measures.val.length = P.measures.length := hrep.2.1.length_eq
  unfold plan.measures.shape_ok
  by_cases hlt : d.val < rp.definitions.val.length
  · have hlt' : ¬ d >= alloc.vec.Vec.len rp.definitions := by
      simpa [UScalar.le_equiv, UScalar.lt_equiv] using hlt
    simp only [hlt', ↓reduceIte]
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D :=
      ⟨P.definitions[d.val]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨dr, hlt2, hdr, hDR⟩ := def_rep_of hrep hD
    rw [vindex_eq _ _ hlt2, hdr]
    simp only [Aeneas.Std.bind_ok]
    simp only [hD, Option.some.injEq, forall_eq']
    have hL : dr.members.val.map (·.label.val) = D.members.map (·.label) :=
      forall₂_map_eq _ _ hDR.1 (fun a b hab => hab.1.1)
    have hT : dr.tables.val.map (·.measure.val) = D.tables.map (·.measure) :=
      forall₂_map_eq _ _ hDR.2.2 (fun a b hab => hab.1.1)
    have hTab : (∀ (i : Nat) (T : ir.program.Table), dr.tables.val[i]? = some T →
        T.measure.val < rp.measures.val.length ∧ (T.rows.val.map (·.name.val)).Nodup) ↔
        ∀ t ∈ D.tables, P.TableOk t := by
      refine forall₂_forall_iff hDR.2.2 (fun a b hab => ?_)
      have hn : a.rows.val.map (·.name.val) = b.rows.map (·.name) :=
        forall₂_map_eq _ _ hab.2 (fun x y hxy => hxy.1.1)
      rw [hn, hab.1.1, hmlen]
      rfl
    refine spec_bind (distinct_labels_spec dr) ?_
    intro b1 hb1
    have h2 : (if b1 = true then plan.measures.distinct_tables dr else ok false) ⦃ ok1 =>
        ok1 = true ↔ ((D.members.map (·.label)).Nodup ∧ (D.tables.map (·.measure)).Nodup) ⦄ := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        rw [hL] at hb1
        simp only [Bool.false_eq_true, false_iff] at hb1 ⊢
        exact fun h => hb1 h.1
      · simp only [↓reduceIte]
        rw [hL] at hb1
        refine spec_mono (distinct_tables_spec dr) ?_
        intro r hr
        rw [hr, hT]
        have hb1' := hb1.mp rfl
        exact ⟨fun h => ⟨hb1', h⟩, fun h => h.2⟩
    refine spec_bind h2 ?_
    intro ok1 hok1
    have hn : dr.tables.val.length ≤ Usize.max := dr.tables.property
    have hloop := scan_all_spec (n := dr.tables.val.length) hn
      (fun fl t => plan.measures.shape_ok_loop.body rp.exprs rp.definitions rp.measures rp.root d fl t)
      (fun t => plan.measures.table_ok rp d t)
      (P := fun t => ∀ T, dr.tables.val[t]? = some T →
        T.measure.val < rp.measures.val.length ∧ (T.rows.val.map (·.name.val)).Nodup)
      ?_ ?_ ok1 0#usize (by simp)
    · unfold plan.measures.shape_ok_loop
      refine spec_bind hloop ?_
      intro ok2 hok2
      have hok2' : ok2 = true ↔ ((D.members.map (·.label)).Nodup ∧ (D.tables.map (·.measure)).Nodup) ∧
          ∀ t ∈ D.tables, P.TableOk t := by
        rw [hok2, hok1, ← hTab]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i T hT => h2 i (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hT).1 T hT⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i _ _ T hT => h2 i T hT⟩
      cases hk : ok2
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine iff_of_false (by simp) fun hS => ?_
        have := hok2'.mpr ⟨⟨hS.1, hS.2.1⟩, hS.2.2.1⟩
        simp [hk] at this
      · simp only [↓reduceIte]
        refine spec_mono (key_ok_spec hDR) ?_
        intro b hb
        rw [hb]
        have hall := hok2'.mp (by rw [hk])
        constructor
        · intro hK
          exact ⟨hall.1.1, hall.1.2, hall.2, hK⟩
        · intro hS
          exact hS.2.2.2
    · intro fl t ht
      unfold plan.measures.shape_ok_loop.body
      cases fl
      · simp
      · rw [vindex_eq _ _ hlt2, hdr]
        simp only [Aeneas.Std.bind_ok]
        by_cases htl : t.val < dr.tables.val.length
        · have htl' : t < alloc.vec.Vec.len dr.tables := by simpa [UScalar.lt_equiv] using htl
          simp [htl, htl']
        · have htl' : ¬ t < alloc.vec.Vec.len dr.tables := by simpa [UScalar.lt_equiv] using htl
          simp [htl, htl']
    · intro t ht
      have h1 := table_ok_spec rp d t hlt2 (by rw [hdr]; exact ht)
      simp only [hdr] at h1
      refine spec_mono h1 ?_
      intro b hb
      rw [hb]
      constructor
      · intro h T hT
        rw [List.getElem?_eq_getElem ht] at hT
        obtain rfl := Option.some.inj hT
        exact h
      · intro h
        exact h _ (List.getElem?_eq_getElem ht)
  · have hlt' : d >= alloc.vec.Vec.len rp.definitions := by
      simpa [UScalar.le_equiv, UScalar.lt_equiv] using hlt
    simp only [hlt', ↓reduceIte, spec_ok]
    simp [List.getElem?_eq_none (show P.definitions.length ≤ d.val by omega)]

end Lemma.Link.Meas
