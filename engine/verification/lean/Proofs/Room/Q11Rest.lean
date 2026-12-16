module
public import Proofs.Room.Q10Fold

/-! `plan::room::fold`, the end of the walk of the program for an occurrence that is not an
application (`foldRest`, the same code in each branch of the Rust): its reads, materialized ids,
`rrfa`, maxima, cells and places (`FoldsN.step`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The end of `fold` for the walk of the program, after the materialized ids `mat` of an occurrence
that is not an application. -/
def foldRest (out : plan.room.Folds) (vw : plan.room.Cnt) (prod : Bool) (f : U128)
    (node : ir.program.Node) (rr mat rr_one rd_w len_a cells : U128) : Result (U128 × plan.room.Folds) := do
  let i38 ← plan.bound.sat_add out.rr rr
  let i39 ← plan.bound.sat_add out.mat mat
  let (c, i40) ←
    if prod
    then
      do
      let i41 ← plan.bound.sat_add rr_one vw.fa
      let i42 ← plan.room.max out.rrfa i41
      ok (vw, i42)
    else ok (vw, out.rrfa)
  let i41 ← plan.room.max out.rdmax rd_w
  let i42 ← plan.room.max out.rrmax rr_one
  let i43 ← plan.room.max out.vmax c.v
  let i44 ← plan.room.max out.eimax c.ei
  let i45 ← plan.room.max out.elmax c.el
  let i46 ← plan.room.max out.famax c.fa
  let i47 ← plan.room.max out.lmax len_a
  let v ← plan.occurrences.node_parts node
  let i48 := alloc.vec.Vec.len v
  let i49 ← lift (UScalar.cast .U128 i48)
  let i50 ← plan.room.max out.partsmax i49
  let i57 ← plan.room.max out.binmax 0#u128
  let i51 ← plan.bound.sat_add out.cells cells
  let i52 ← plan.bound.sat_add 1#u128 rr_one
  let i53 ← plan.bound.sat_mul i52 cells
  let i54 ← plan.bound.sat_add out.cells_runs i53
  let i55 ← plan.bound.sat_add out.places f
  let i56 ← plan.bound.sat_add rr_one c.fa
  ok (i56,
    {
      out
        with
        vmax := i43,
        eimax := i44,
        elmax := i45,
        famax := i46,
        lmax := i47,
        partsmax := i50,
        binmax := i57,
        rdmax := i41,
        rrmax := i42,
        cells := i51,
        cells_runs := i54,
        rr := i38,
        mat := i39,
        places := i55,
        rrfa := i40
    })

theorem foldRest_spec (P : Program) [policy : ReadPolicy P] (A : Annotations) (N n : Nat) (M : Nat → Nat → Nat)
    (e1 mm : Nat) (o : Occ) (out : plan.room.Folds) (X : FoldsN) (hX : FoldsRep P out n X)
    (vw : plan.room.Cnt) (prod : Bool) (f : U128) (node : ir.program.Node)
    (rr mat rr_one rd_w len_a cells : U128)
    (hrrE : rr.val = cl (o.rr P A N)) (hmat : mat.val = cl (matG P A N M e1 mm o))
    (hrrone : rr_one.val = cl (o.rrOne P A N)) (hvw : CntRep vw (cnt P A N o.W o.e o.a))
    (hprod : prod = o.prod) (hrdw : rd_w.val = cl (o.rdW P A N))
    (hlena : len_a.val = cl (len o.a)) (hPRl : (nodeParts node).length = o.e.parts.length)
    (hPLm : o.e.parts.length ≤ Usize.max) (hcells : cells.val = cl (o.cells P A N false))
    (hf : f.val = cl o.F) (hargs : (X.step P A N false n M e1 mm o).args = X.args)
    (hbin : appBinders o = 0) :
    foldRest out vw prod f node rr mat rr_one rd_w len_a cells ⦃ r =>
      r.1.val = cl (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa) ∧
      FoldsRep P r.2 n (X.step P A N false n M e1 mm o) ∧ r.2.root = out.root ⦄ := by
  unfold foldRest
  step with sat_add_cl out.rr rr _ _ hX.rr hrrE as ⟨k38, hk38⟩
  step with sat_add_cl out.mat mat _ _ hX.mat hmat as ⟨k39, hk39⟩
  apply spec_bind (Pₘ := fun (q : plan.room.Cnt × U128) => q.1 = vw ∧
    q.2.val = cl (if o.prod then max X.rrfa (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa)
      else X.rrfa))
  · rw [hprod]
    cases o.prod <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (spec_ok _).mpr ⟨rfl, hX.rrfa⟩
    · step with sat_add_cl rr_one vw.fa _ _ hrrone hvw.fa as ⟨k41, hk41⟩
      step with max_cl out.rrfa k41 _ _ hX.rrfa hk41 as ⟨k42, hk42⟩
      exact hk42
  rintro ⟨c, k40⟩ ⟨hc, hk40⟩
  dsimp only at hc hk40 ⊢
  subst c
  step with max_cl out.rdmax rd_w _ _ hX.rdmax hrdw as ⟨k41, hk41⟩
  step with max_cl out.rrmax rr_one _ _ hX.rrmax hrrone as ⟨k42, hk42⟩
  step with max_cl out.vmax vw.v _ _ hX.vmax hvw.v as ⟨k43, hk43⟩
  step with max_cl out.eimax vw.ei _ _ hX.eimax hvw.ei as ⟨k44, hk44⟩
  step with max_cl out.elmax vw.el _ _ hX.elmax hvw.el as ⟨k45, hk45⟩
  step with max_cl out.famax vw.fa _ _ hX.famax hvw.fa as ⟨k46, hk46⟩
  step with max_cl out.lmax len_a _ _ hX.lmax hlena as ⟨k47, hk47⟩
  obtain ⟨pv, hpv, hpvv⟩ := node_parts_ids _ (by rw [hPRl]; omega)
  rw [hpv]
  simp only [bind_ok]
  step with castU128_cl (alloc.vec.Vec.len pv) as ⟨k49, hk49⟩
  have hk49' : k49.val = cl o.e.parts.length := by
    rw [hk49, alloc.vec.Vec.len_val, ← hPRl, ← hpvv]
    simp [Lemma.Link.ids]
  step with max_cl out.partsmax k49 _ _ hX.partsmax hk49' as ⟨k50, hk50⟩
  step with max_cl out.binmax 0#u128 _ 0 hX.binmax (by simp [cl_zero]) as ⟨k57, hk57⟩
  step with sat_add_cl out.cells cells _ _ hX.cells hcells as ⟨k51, hk51⟩
  step with sat_add_cl 1#u128 rr_one 1 _ cl_one' hrrone as ⟨k52, hk52⟩
  step with sat_mul_cl k52 cells _ _ hk52 hcells as ⟨k53, hk53⟩
  step with sat_add_cl out.cells_runs k53 _ _ hX.cellsRuns hk53 as ⟨k54, hk54⟩
  step with sat_add_cl out.places f _ _ hX.places hf as ⟨k55, hk55⟩
  step with sat_add_cl rr_one vw.fa _ _ hrrone hvw.fa as ⟨k56, hk56⟩
  exact ⟨hk56, ⟨hk43, hk44, hk45, hk46, hk47, hk50, by rw [hk57]; simp [FoldsN.step, hbin], hk41, hk42, hk51, hk38, hk39, hk55,
    by rw [hk40]; rfl, hargs ▸ hX.args, hX.len, hX.ok, hk54⟩⟩

end Lemma.Link.RoomQ
