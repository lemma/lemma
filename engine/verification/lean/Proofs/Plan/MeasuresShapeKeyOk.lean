module
public import Proofs.Plan.KeyShape
public import Proofs.Plan.MeasuresShapeLoops

/-! `key_ok` of `engine/src/core/plan/measures.rs` decides `Program.KeyOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem key_distinct_spec (program : ir.program.Program) (d : Usize)
    (hd : d.val < program.definitions.val.length) :
    plan.measures.key_distinct program d ⦃ b => b = true ↔
      ((program.definitions.val[d.val]).key.val.map (·.val)).Nodup ⦄ := by
  unfold plan.measures.key_distinct
  rw [vindex_eq _ _ hd]
  simp only [Aeneas.Std.bind_ok]
  unfold plan.measures.key_distinct_loop0
  set key := (program.definitions.val[d.val]).key with hkey
  have hn : key.val.length ≤ Usize.max := key.property
  have h := scan_pairs0_spec (n := key.val.length) hn
    (fun fl i => plan.measures.key_distinct_loop0.body key fl i)
    (fun i j => plan.measures.key_distinct_loop0_loop0 key true i j)
    (Q := fun i k => (key.val.map (·.val))[i]? ≠ (key.val.map (·.val))[k]?)
    ?_ ?_ true
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp
  · intro fl i hi
    unfold plan.measures.key_distinct_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < key.val.length
      · have hlt' : i < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i j hi hj
    unfold plan.measures.key_distinct_loop0_loop0
    have hi' : i.val < key.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.measures.key_distinct_loop0_loop0.body key i fl k)
      (fun k => do
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) key i
        let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) key k
        ok (i2 != i3))
      (P := fun k => (key.val.map (·.val))[i.val]? ≠ (key.val.map (·.val))[k]?)
      ?_ ?_ true j (by omega)
    · refine spec_mono h2 ?_
      intro r hr
      rw [hr]
      simp
    · intro fl k hk
      unfold plan.measures.key_distinct_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt : k.val < key.val.length
        · have hlt' : k < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
    · intro k hk
      rw [vindex_eq _ _ hi', vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne]
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk]

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {l : List α} {m : List β} (f : α → γ)
    (g : β → γ) (h : List.Forall₂ R l m) (hfg : ∀ a b, R a b → f a = g b) :
    l.map f = m.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hfg _ _ hr, ih]

theorem key_ok_spec {rp : ir.program.Program} {members : eval.table.KeyTable}
    (ht : KeyTableRep members (onTwo (memberAt rp))) (d : Usize)
    {nodes : List ir.program.Node} {dr : ir.program.Definition} {D : Definition}
    (hd : d.val < rp.definitions.val.length) (hdr : rp.definitions.val[d.val] = dr)
    (hD : DefRep nodes dr D) :
    plan.measures.key_ok members rp d ⦃ b => b = true ↔ Program.KeyOk D ⦄ := by
  unfold plan.measures.key_ok
  step with (key_distinct_spec rp d hd) as ⟨distinct, hd'⟩
  have eq := forall₂_map_eq (fun (u : Usize) => u.val) (fun n : Nat => n) hD.2.1
    (fun _ _ h => h.1)
  simp [hdr, eq] at hd'
  cases distinct
  · have hn : ¬ D.key.Nodup := fun h => Bool.false_ne_true (hd'.mpr h)
    simp [spec_ok, Program.KeyOk, hn]
  · have hn := hd'.mp rfl
    simp only [↓reduceIte]
    step as ⟨dr1, h1⟩
    rw [h1, hdr]
    step with (key_shape_spec ht d (by rw [List.getElem?_eq_getElem hd, hdr]) hD) as ⟨o, ho⟩
    have valid := KeyShape.valid_iff hn ho
    cases o with
    | none => simpa [spec_ok] using valid
    | some b => cases b <;> simpa [spec_ok] using valid

end Lemma.Link.Meas
