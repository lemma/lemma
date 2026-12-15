module
public import Proofs.Table.AppsInv

/-! A step of a walk of the search for the applications: marking a node that is no application
keeps `TabInv` (`tab_mark`), and marking an application inserts its name with the next position
when the definition has no application of that name, and keeps `TabInv` (`tab_insert`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

theorem stamped_set {seen : List Usize} {st x e : Nat} {u : Usize}
    (h : Stamped (seen.set x u) st e) : e = x ∨ Stamped seen st e := by
  by_cases hx : x = e
  · exact Or.inl hx.symm
  · right
    unfold Stamped at h ⊢
    rwa [List.getElem?_set_ne hx] at h

theorem stamped_set_of {seen : List Usize} {st x e : Nat} {u : Usize} (hx : x ≠ e)
    (h : Stamped seen st e) : Stamped (seen.set x u) st e := by
  unfold Stamped at h ⊢
  rwa [List.getElem?_set_ne hx]

theorem stamped_set_self {seen : List Usize} {st x : Nat} {u : Usize} (hx : x < seen.length)
    (hu : u.val = st) : Stamped (seen.set x u) st x := by
  simp [Stamped, List.getElem?_set_self hx, hu]

/-- `KeyFinal` holds of a table with the same value of the key and more applications after. -/
theorem keyFinal_mono {rp : ir.program.Program} {kt kt' : eval.table.KeyTable}
    {apps apps' : List eval.context.Application} {a n c : Nat}
    (h : KeyFinal rp kt apps a n c) (hk : keyGet kt' a n c = keyGet kt a n c)
    (hp : apps <+: apps') : KeyFinal rp kt' apps' a n c := by
  unfold KeyFinal at h ⊢
  rw [hk]
  split
  · next k hk' =>
    rw [hk'] at h
    obtain ⟨hc, D, ap, i, r, hD, ha, hr, ho, hf, hfirst⟩ := h
    obtain ⟨l, rfl⟩ := hp
    refine ⟨hc, D, ap, i, r, hD, ?_, hr, ho, hf, hfirst⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
    exact ha
  · next hk' =>
    rw [hk'] at h
    exact h

/-- The value of a key of the definition `d` after the insert of the key `(du, nm, 0)` with
`du.val = d`. -/
theorem keyGet_insert_other {kt kt' : eval.table.KeyTable} {key : Usize × Usize × Usize}
    {value : Usize} {p : Bool × eval.table.KeyTable} (h : Inserted kt key value p) (hp : p.2 = kt')
    {a b c : Nat} (hne : ¬ (key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c)) :
    keyGet kt' a b c = keyGet kt a b c := by
  rw [← hp, keyGet_inserted h, ite_eq_right_of_eq_false _ _ (eq_false hne), Option.or_none]

/-- Marking a node that is no application keeps `TabInv`. -/
theorem tab_mark {rp : ir.program.Program} {d : Nat} {R : List (Option Usize × Usize)} {K : Nat}
    {kt : eval.table.KeyTable} {apps : List eval.context.Application} {seen : List Usize}
    {x : Nat} {node : ir.program.Node} (h : TabInv rp d R K kt apps seen)
    (hx : rp.exprs.nodes.val[x]? = some node) (hnone : appName node = none) (u : Usize) :
    TabInv rp d R K kt apps (seen.set x u) := by
  obtain ⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩ := h
  refine ⟨hw, hl, hsl, hfin, hgt, hc, fun n => ?_⟩
  have := hpart n
  unfold KeyPartial at this ⊢
  split
  · next k hk => rw [hk] at this; exact this
  · next hk =>
    rw [hk] at this
    intro e he
    rcases stamped_set he with rfl | he
    · rw [isAppNamed_iff hx, hnone]; simp
    · exact this e he

/-- Marking the application `x` with the name `nm`, reached from the root `k` of `R`, whose earlier
roots reach marked nodes only, and the first application with the name in the order of the search
from that root when the definition has none yet: the insert of its key with the next position, and the push of the
application when the key is new, keep `TabInv`. -/
theorem tab_insert {rp : ir.program.Program} {d k : Nat} {R : List (Option Usize × Usize)}
    {kt kt2 : eval.table.KeyTable} {apps : List eval.context.Application} {seen : List Usize}
    {x : Usize} {node : ir.program.Node} {nm du lu : Usize} {owner : Option Usize} {ρ : Usize}
    {b1 : Bool} (h : TabInv rp d R (k + 1) kt apps seen)
    (hx : rp.exprs.nodes.val[x.val]? = some node) (happ : appName node = some nm)
    (hR : R[k]? = some (owner, ρ)) (hreach : ReachesOutside rp.exprs.nodes.val ρ.val x.val)
    (hprev : ∀ e, Reached rp.exprs.nodes.val (R.take k) e → Stamped seen (d + 1) e)
    (hfirst : keyGet kt d nm.val 0 = none →
      (outsideOrder rp.exprs.nodes.val ρ.val).find? (isApplicationNamed rp.exprs.nodes.val nm.val) =
        some x.val)
    (hdu : du.val = d) (hlu : lu.val = apps.length)
    (hins : Inserted kt (du, nm, 0#usize) lu (b1, kt2)) (hw2 : WfKeyTable kt2)
    (hsa : b1 = true → Lemma.Bytes.SlotsAdd kt.entries.val.length kt.slots.val.length
      kt2.slots.val.length) (u : Usize) :
    TabInv rp d R (k + 1) kt2
      (if b1 then apps ++ [({ owner := owner, expr := x } : eval.context.Application)] else apps)
      (seen.set x.val u) ∧ kt2.entries.val.length ≤ kt.entries.val.length + 1 := by
  obtain ⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩ := h
  have hsl2 : kt2.slots.val.length ≤ max 16 (4 * kt2.entries.val.length) :=
    Lemma.Bytes.Inserted.slots_le (p := (b1, kt2)) hins hsa hsl
  have hpre : apps <+: (if b1 then apps ++ [({ owner := owner, expr := x } :
      eval.context.Application)] else apps) := by
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  have hother : ∀ a b c, ¬ (d = a ∧ nm.val = b ∧ 0 = c) → keyGet kt2 a b c = keyGet kt a b c :=
    fun a b c hne => keyGet_insert_other hins rfl (by simpa [hdu] using hne)
  have hlen : (if b1 then apps ++ [({ owner := owner, expr := x } : eval.context.Application)]
      else apps).length = kt2.entries.val.length ∧ kt2.entries.val.length ≤ kt.entries.val.length + 1 := by
    rcases hins with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩
    · simp only [↓reduceIte, List.length_append, List.length_singleton]
      show _ = kt2.entries.val.length ∧ kt2.entries.val.length ≤ _
      rw [he]; simp [hl]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      show _ = kt2.entries.val.length ∧ kt2.entries.val.length ≤ _
      rw [he]; omega
  refine ⟨⟨hw2, hlen.1, hsl2, fun a n c ha => keyFinal_mono (hfin a n c ha) (hother a n c (by omega)) hpre,
    fun a n c ha => by rw [hother a n c (by omega)]; exact hgt a n c ha,
    fun n c hc0 => by rw [hother d n c (by omega)]; exact hc n c hc0, fun n => ?_⟩, hlen.2⟩
  have hp := hpart n
  unfold KeyPartial at hp ⊢
  by_cases hn : nm.val = n
  · subst hn
    cases hk : keyGet kt d nm.val 0 with
    | some k' =>
      rw [hk] at hp
      have : keyGet kt2 d nm.val 0 = some k' := by
        rw [keyGet_inserted hins, hk]; rfl
      rw [this]
      obtain ⟨ap, i, r, ha, hi, hr, ho, hf, hne⟩ := hp
      refine ⟨ap, i, r, ?_, hi, hr, ho, hf, hne⟩
      obtain ⟨l, hl'⟩ := hpre
      rw [← hl', List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
      exact ha
    | none =>
      rw [hk] at hp
      have hins0 := hins
      rcases hins with ⟨rfl, -, he⟩ | ⟨rfl, hex, -⟩
      · have : keyGet kt2 d nm.val 0 = some apps.length := by
          rw [keyGet_inserted hins0, hk]
          simp [hdu, hlu]
        rw [this]
        refine ⟨{ owner := owner, expr := x }, k, (owner, ρ), by simp, by omega, hR, rfl,
          ⟨hreach, (isAppNamed_iff hx).mpr (by simp [happ])⟩, ?_, hfirst hk⟩
        intro j r' hj hr' e hae
        have hmem : r' ∈ R.take k := List.mem_iff_getElem?.mpr ⟨j, by
          rw [List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true hj)]; exact hr'⟩
        exact hp e (hprev e ⟨r', hmem, hae.1⟩) hae.2
      · exfalso
        have := keyGet_some_of_entry hex
        simp only [hdu] at this
        exact this hk
  · rw [hother d n 0 (by omega)]
    split
    · next k' hk =>
      rw [hk] at hp
      obtain ⟨ap, i, r, ha, hi, hr, ho, hf, hne⟩ := hp
      refine ⟨ap, i, r, ?_, hi, hr, ho, hf, hne⟩
      obtain ⟨l, hl'⟩ := hpre
      rw [← hl', List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
      exact ha
    · next hk =>
      rw [hk] at hp
      intro e he
      rcases stamped_set he with rfl | he
      · rw [isAppNamed_iff hx, happ]; simpa using hn
      · exact hp e he

end Lemma.Link.TableSpec
