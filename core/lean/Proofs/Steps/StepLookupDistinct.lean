module
public import Proofs.ListKeys
public import Proofs.Determinism
public import Proofs.Steps.StepLookupBase

/-! The tables that a `lookup` of an answer reads are distinct: the table that a place of `es` has is
the table that the reachable answer `E` has (`determinism`), and the reachable answers have distinct
tables (`listKeys_of_reachable`). -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Classical

theorem kd_ofEntries_exists {es : List Entry} {x : Place} {v : Outcome}
    (h : Memo.ofEntries es x = some v) : ∃ e ∈ es, e.place = x ∧ e.outcome = v := by
  unfold Memo.ofEntries at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

/-- A table that a place of the reads of a `lookup` of a reachable answer `E` has in the answer `es`
has distinct rows. -/
theorem lookup_tables_distinct {c : Ctx} {es E : List Entry} (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hR : ∀ (i : Nat) (e : Entry), E[i]? = some e →
      PlacedIn c E e.place ∨ ReadLater E i)
    {Φ : Frame} {xt : Expr} {xks : List Expr} (hh : HasEntry E ⟨Φ, .lookup xt xks⟩)
    {π' : Place} (hπ' : π' ∈ (⟨Φ, xt⟩ :: xks.map fun e => (⟨Φ, e⟩ : Place)))
    {rows : List (Instance × List Value)} (hm : Memo.ofEntries es π' = some (.val (.keyed rows))) :
    Distinct rows := by
  obtain ⟨e, he, hpe⟩ := hh
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE.2 i e hi
  rw [hpe] at hstep
  generalize e.reads = rs at hstep
  generalize e.outcome = oo at hstep
  cases hstep with
  | lookup hgets hstr =>
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (gets_defd' hgets π' hπ')
    obtain ⟨e2, he2, hp2, ho2⟩ := kd_ofEntries_exists ho
    have he2' : e2 ∈ E := List.mem_of_mem_take he2
    obtain ⟨e1, he1, hp1, ho1⟩ := kd_ofEntries_exists hm
    obtain ⟨hoo, -⟩ := determinism c es E hA hE e1 he1 e2 he2' (by rw [hp1, hp2])
    have hk : o = .val (.keyed rows) := by rw [← ho2, ← hoo, ho1]
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he2'
    have hlk := ListKeysProof.listKeys_of_reachable hE hR j e2 hj
    exact (hlk.1 rows (by rw [ho2, hk])).1


/-- A key whose parts have the types of parts of which only the last is a range has a range at most
at its last place: a part of a plain type is no range. -/
theorem kd_rangeLast_of_parts {key : List Value} {ps : List KeyPart}
    (hk : List.Forall₂ KeyPartOk key ps) (hl : ∀ p ∈ ps.dropLast, ¬ p.IsRange) :
    Lemma.Link.KeyRangeLast key := by
  intro k v hv hk1 a b hab
  subst hab
  have hlen : key.length = ps.length := hk.length_eq
  have hkl : k < key.length := (List.getElem?_eq_some_iff.mp hv).1
  have hkv : key[k] = .range a b := by
    rw [List.getElem?_eq_getElem hkl] at hv; exact Option.some.inj hv
  obtain ⟨hkp, hok⟩ := Lemma.Proofs.kd_forall₂_getElem hk hkl
  rw [hkv] at hok
  have hdrop : ps[k] ∈ ps.dropLast := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩
  have hnr := hl _ hdrop
  cases hp : ps[k] with
  | range h => rw [hp] at hnr; exact hnr trivial
  | plain h =>
    rw [hp] at hok
    cases h <;> simp [KeyPartOk, Part.elem, Value.OfElem] at hok

/-- The table of a typed `lookup` is typed at a table type. -/
theorem typed_lookup_table {P : Program} {Γ : Scope} {x : Expr} {T : Ty} (h : Typed P Γ x T) :
    ∀ t ks, x = .lookup t ks → ∃ s ps, Typed P Γ t (.keyed s ps) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | lookup ht _ _ _ =>
    intro t ks hx
    cases hx
    exact ⟨_, _, ht⟩
  | _ => intro t ks hx; cases hx

/-- A table that the table place of a `lookup` of a reachable answer `E` has in the answer `es` has
keys with a range at most at their last place: the place is typed at a table type, whose parts
have a range at most at the last place (`Ty.WF`), and its outcome has that type (`SoundIn`). -/
theorem lookup_tables_rangeLast {c : Ctx} {L : Limits} {es E : List Entry} (hS : Setup c c.ann L)
    (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hR : ∀ (i : Nat) (e : Entry), E[i]? = some e →
      PlacedIn c E e.place ∨ ReadLater E i)
    {Φ : Frame} {xt : Expr} {xks : List Expr} (hh : HasEntry E ⟨Φ, .lookup xt xks⟩)
    {rows : List (Instance × List Value)} (hm : Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows))) :
    ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2 := by
  obtain ⟨e, he, hpe⟩ := hh
  have hfr := framed_all' hS hE hR e he
  rw [hpe] at hfr
  rcases hfr with ⟨d, Γ, a, ns, hF, hOcc, T', hT⟩ | ⟨m, u, j, heq, -⟩
  · -- the table is typed at a table type
    obtain ⟨s, ps, ht⟩ := typed_lookup_table hT xt xks rfl
    have hbw : ∀ T ∈ Γ.binders, T.WF c.prog Γ.definition := by
      cases hF with
      | mk hw _ _ _ _ _ => exact hw
    have hw := typedWF c c.ann L Γ xt (.keyed s ps) hS hbw ht
    obtain ⟨F, b, hLong⟩ := infra.occLong c c.ann L d Γ ns _ a hS hOcc
    cases hLong with
    | node hlen _ _ =>
    have hlen' : 0 < a.parts.length := by simp [Expr.parts] at hlen; omega
    have hp : (xt, a.parts[0]) ∈ (Expr.lookup xt xks).parts.zip a.parts := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp [Expr.parts]; omega, by simp [Expr.parts]⟩
    have hOcc' := Occ.part hOcc hp (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
    have hsnd : SoundIn c c.ann (Memo.ofEntries es) := by
      have := soundIn_take infra families hS hA es.length
      rwa [List.take_length] at this
    have hty := hsnd ⟨Φ, xt⟩ _ hm d Γ _ ns _ hF hOcc' ht
    have hv : ValTy c.prog c.ann Φ (.keyed rows) (.keyed s ps) _ := hty
    cases hv with
    | keyed _ _ _ _ _ hk =>
      intro r hr
      exact kd_rangeLast_of_parts (hk r hr) hw.2.2
  · cases heq

end Lemma.Link.Lists
