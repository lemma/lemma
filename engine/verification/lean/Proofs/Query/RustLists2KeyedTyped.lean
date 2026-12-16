module
public import Proofs.Room.ReadMax

public import Proofs.Query.RustLists2KeyedErr
public import Proofs.Steps.PinnedKeyed
public import Proofs.QueryOutcomeProgress

/-! The typing premises of `keyed` from the world (`TS.Hyp`) and a good
`unique`/`index` place: an instance an element of a list of the list place may be forced to has
key places (`hKP` of `KeyedPrem`), and an element that may be forced may be forced to an outcome
that fits (`KeyedTyped`, the premise of `keyedErrPost_holds`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Lemma.Ir.QueryDepthW.Family Lemma.Ir.OutcomeReach

section Typed

variable {w : World} {A : Annotations} {L : Limits}

/-- A value of a type of an element of instances is an instance. -/
theorem valTyW_inst_of {P : Program} {Φ : Ir.Frame} {v : Value} {E : Elem} {n : Nat}
    {s : Finset Nat} (h : ValTyW P A Φ v (.elem E) n) (hs : E.instDefs = some s) :
    ∃ j, v = .inst j := by
  cases E <;> simp [Elem.instDefs] at hs
  all_goals
    cases h with
    | scalar h => exact absurd h (by cases v <;> simp [Value.OfElem])
    | _ => exact ⟨_, rfl⟩

/-- The key places of an instance of a definition with key parts exist. -/
theorem keyPlaces_some {P : Program} {j : Instance} {D : Definition}
    (hD : P.definitions[j.definition]? = some D) {ps : List KeyPart} (hkp : D.keyParts = some ps) :
    ∃ qs, keyPlaces P j = some qs := by
  unfold Definition.keyParts at hkp
  obtain ⟨places, hpl⟩ := ProgressKeyed.mapM_member_places (j := j) _ hkp
  exact ⟨places, by simp [keyPlaces, hD, hpl]⟩

/-- The typing of the list place of `unique` and `index` at a good place: a list of elements of
instances of definitions with key parts. -/
theorem keyed_listTy (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) :
    ∃ d Γ ns pa E s ps, PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns pa ∧
      Typed w.ctx.prog Γ l (.list E) ∧ E.instDefs = some s ∧ KeyParts w.ctx.prog s ps := by
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 (p := l) (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> simp [Expr.IsGiven])
    (by rcases hx with rfl | rfl <;> simp [Expr.parts])
  rcases hx with rfl | rfl
  · cases hT0 with
    | unique hlT hs hk => exact ⟨d, Γ, ns, pa, _, _, _, ⟨hpa, hP.2⟩, hlT, hs, hk⟩
  · cases hT0 with
    | index hlT hs hk _ => exact ⟨d, Γ, ns, pa, _, _, _, ⟨hpa, hP.2⟩, hlT, hs, hk⟩

/-- **The elements of a list of the list place of `unique` and `index`** at a good place: an
instance one may be forced to has key places, and one that may be forced may be forced to an
outcome that fits. -/
theorem keyed_elems_typed (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {v : Value} {ts : List Thunk}
    (hm : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, (∀ j, ForceOut w t (.val (.inst j)) → ∃ qs, keyPlaces w.ctx.prog j = some qs) ∧
      ((∃ o, ForceOut w t o) → ∃ o, ForceOut w t o ∧ KeyFit w o) := by
  have hR := Rank.ranked_world H
  obtain ⟨d, Γ, ns, pa, E, s, ps, hPl, hlT, hs, hk⟩ := keyed_listTy H hx hg
  have hts := (valTyW_elems (mayOut_ok H hm v rfl (not_rigid_of_asList hv) d Γ ns pa hPl _
    hlT) hv).2
  have hgl : GoodP w A ⟨Φ, l⟩ :=
    (hR.operand hg (by rcases hx with rfl | rfl <;> simp)).1
  intro t ht
  have hinst : ∀ j, ForceOut w t (.val (.inst j)) → ∃ qs, keyPlaces w.ctx.prog j = some qs := by
    intro j hft
    have hrig : ¬ (Value.inst j).Rigid := fun h0 => Value.Rigid.ne_inst h0 j rfl
    obtain ⟨-, hds⟩ := inst_fact (forceOut_ok H hft _ rfl hrig Φ _ 0 (hts t ht))
    obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hds s hs)
    exact keyPlaces_some hD hkpD
  refine ⟨hinst, fun ⟨o, hfo⟩ => ?_⟩
  cases t with
  | ready u =>
    have htu : ValTyW w.ctx.prog A Φ u (.elem E) 0 := by
      have h' := hts _ ht
      cases h' with
      | ready h => exact h
    obtain ⟨j, rfl⟩ := valTyW_inst_of htu hs
    obtain ⟨qs, hq⟩ := hinst j .ready
    exact ⟨_, .ready, Or.inr ⟨j, qs, rfl, hq⟩⟩
  | pending e Ψ =>
    rw [forceOut_pending_iff] at hfo
    have hge : GoodP w A ⟨Ψ, e⟩ := (hR.elem hgl (ElemFrom.list hm hv ht)).1
    obtain ⟨o', hmo', hty⟩ := typed_exists H hge hfo
    cases o' with
    | violation S hS => exact ⟨_, .pending hmo', Or.inl fun u h => by cases h⟩
    | val u =>
      have hall := hty.1 u rfl
      have hut : ValTyW w.ctx.prog A Φ u (.elem E) 0 :=
        pending_val (R := fun _ => True) (hts _ ht)
          (fun v' hv' _ => by cases hv'; exact hall) trivial
      obtain ⟨j, rfl⟩ := valTyW_inst_of hut hs
      obtain ⟨qs, hq⟩ := hinst j (.pending hmo')
      exact ⟨_, .pending hmo', Or.inr ⟨j, qs, rfl, hq⟩⟩

/-- **`KeyedTyped`** at a good `unique`/`index` place. -/
theorem keyedTyped_of (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) : KeyedTyped w Φ l :=
  fun _ _ hm hv t ht => (keyed_elems_typed H hx hg hm hv t ht).2

/-- **`hKP` of `KeyedPrem`** at a good `unique`/`index` place: an instance among the values of an
element whose places are given has key places. -/
theorem keyedKP_of (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) {v : Value} {ts : List Thunk}
    (hm : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ ps) → ∀ u ∈ elemVals (repOf (hideR ps R)) t, ∀ j,
      u = .inst j → ∃ qs, keyPlaces w.ctx.prog j = some qs := by
  intro t ht hrd u hu j hj
  subst hj
  refine (keyed_elems_typed H hx hg hm hv t ht).1 j ?_
  cases t with
  | ready u' =>
    simp only [elemVals, List.mem_singleton] at hu
    subst hu
    exact .ready
  | pending e Ψ =>
    have hρ : (⟨Ψ, e⟩ : Place) ∈ ps := hrd _ (List.mem_singleton_self _)
    simp only [elemVals, List.mem_map, Value.inst.injEq] at hu
    obtain ⟨j', hj', rfl⟩ := hu
    have hj'' : j' ∈ (R ⟨Ψ, e⟩).rep.parts.insts := by
      rw [← hideR_of_mem (R := R) hρ]
      exact hj'
    exact .pending (((hA _ hρ).insts j').mpr hj'')

/-- What a choice of an element gives: an instance with its key places. -/
theorem choiceE_some {P : Program} {Rp : Place → ARep} {u : Value}
    {e : Instance × List Place × Bool} (h : choiceE P Rp u = some e) :
    ∃ j qs, u = .inst j ∧ keyPlaces P j = some qs ∧ e.1 = j ∧ e.2.1 = qs := by
  cases u with
  | inst j =>
    simp only [choiceE] at h
    split at h
    · rename_i qs hq
      split_ifs at h
      cases h
      exact ⟨j, qs, rfl, hq, rfl, rfl⟩
    · cases h
  | _ => simp [choiceE] at h

/-- An instance among the values of an element of a list (given places hidden off `ps`) is one the
element may be forced to. -/
theorem forceOut_of_elemVals {w : World} {ps : List Place} {R : Place → ARec}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) {t : Thunk} {j : Instance}
    (hu : Value.inst j ∈ elemVals (repOf (hideR ps R)) t) : ForceOut w t (.val (.inst j)) := by
  cases t with
  | ready u' =>
    simp only [elemVals, List.mem_singleton] at hu
    subst hu
    exact .ready
  | pending e Ψ =>
    simp only [elemVals, List.mem_map, Value.inst.injEq] at hu
    obtain ⟨j', hj', rfl⟩ := hu
    by_cases hρ : (⟨Ψ, e⟩ : Place) ∈ ps
    · have hj'' : j' ∈ (R ⟨Ψ, e⟩).rep.parts.insts := by
        rw [← hideR_of_mem (R := R) hρ]
        exact hj'
      exact .pending (((hA _ hρ).insts j').mpr hj'')
    · rw [repOf, hideR_hid hρ] at hj'
      simp [ARep.empty, ARep.parts, AParts.empty] at hj'

/-- **`hlast` of `KeyedPrem`** at a good `unique`/`index` place: the keys of the rows of the one
pick have a range at most at their last part. A key value is the head of the values of a given key
place that is not `Top`, so the place has no `present` source and the value is typed
(`pinned_typed`): of its key part; or the default `.bool false`. A definition with a key has ranges
at most at its last key part (`Program.KeyOk`). -/
theorem keyedLast_of (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hgs : ∀ ρ ∈ ps, GoodP w A ρ)
    {v : Value} {ts : List Thunk} (hm : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) :
    ∀ r ∈ rows1 w.ctx.prog (repOf (hideR ps R)) ts, KeyRangeLast r.2 := by
  obtain ⟨d, Γ, ns, pa, E, s, kps, hPl, hlT, hs, hk⟩ := keyed_listTy H hx hg
  have hts := (valTyW_elems (mayOut_ok H hm v rfl (not_rigid_of_asList hv) d Γ ns pa hPl _
    hlT) hv).2
  intro r hr
  simp only [rows1, List.mem_flatMap] at hr
  obtain ⟨t, ht, hr⟩ := hr
  simp only [oneRowOf, List.mem_map] at hr
  obtain ⟨e, he, rfl⟩ := hr
  simp only [elemEs, List.mem_filterMap] at he
  obtain ⟨u, hu, hce⟩ := he
  obtain ⟨j, qs, rfl, hq, he1, he2⟩ := choiceE_some hce
  rw [he2]
  have hft := forceOut_of_elemVals hA hu
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => Value.Rigid.ne_inst h0 j rfl
  obtain ⟨hi, -⟩ := inst_fact (forceOut_ok H hft _ rfl hrig Φ _ 0 (hts t ht))
  have hq' := hq
  unfold keyPlaces at hq'
  obtain ⟨D, hD, hmq⟩ := Option.bind_eq_some_iff.mp hq'
  have hql : qs.length = D.key.length := FKeyed.mapM_length hmq
  intro k y hy hk1 a b hab
  subst hab
  simp only [List.length_map] at hk1
  by_cases hne : D.key = []
  · rw [hne, List.length_nil] at hql
    omega
  have hKO := (H.setup.planned.haccepted.htyped.2.2 _ D hD).1.2.2.2
  obtain ⟨kps', hkp', hrl⟩ := hKO.2.2 hne
  have hX := FKeyed.keyPlaces_forall₂ hD (fun p kp => ∀ x, OutAll w A p x → KeyPartOk x kp)
    (fun _ _ _ _ hm' hty hkp _ hx' => keyMember_partOk H hi hD hm' hty hkp hx') hkp' hq
  have hkl : k < qs.length := by omega
  obtain ⟨hk2, hok⟩ := kd_forall₂_getElem hX hkl
  rw [List.getElem?_map, List.getElem?_eq_getElem hkl] at hy
  simp only [Option.map_some, Option.some.injEq] at hy
  -- the value is the head of the values of the key place
  set q := qs[k] with hqdef
  have hmem : Value.range a b ∈ (repOf (hideR ps R) q).valuesR := by
    cases hvr : (repOf (hideR ps R) q).valuesR with
    | nil => rw [hvr] at hy; simp at hy
    | cons z zs => rw [hvr] at hy; simp only [List.headD_cons] at hy; subst hy; simp
  have hqps : q ∈ ps := by
    by_contra hn
    rw [repOf, hideR_hid hn] at hmem
    simp [ARep.empty, ARep.valuesR, AParts.empty] at hmem
  rw [repOf, hideR_of_mem hqps, ARep.mem_valuesR] at hmem
  have hnt := values_notTop hmem
  have hmo := (rep_values (hA q hqps) hnt _).mp hmem
  have hnp : ¬ MayBePresent w q := fun h => by
    rw [← rep_isTop (hA q hqps)] at h
    rw [hnt] at h
    cases h
  have hall := pinned_typed H q (hgs q hqps) _ hmo hnp
  have hko := hok _ hall
  have hlk := hX.length_eq
  have hdrop : kps'[k] ∈ kps'.dropLast := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩
  have hnr := hrl _ hdrop
  cases hp : kps'[k] with
  | range h => rw [hp] at hnr; exact hnr trivial
  | plain h =>
    rw [hp] at hko
    cases h <;> simp [KeyPartOk, Part.elem, Value.OfElem] at hko

/-- The key of a definition of a planned program is at most `largest` (`2^20`) labels: its key is
distinct labels of its members (`Program.KeyOk`), at most `largest` (`TooLarge`); as
`key_len_le_largest`, from `Setup`. -/
theorem defKey_len_largest {c : Ctx} (hS : Setup c A L) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) : D.key.length ≤ 2 ^ 20 := by
  have hok := (hS.planned.haccepted.htyped.2.2 _ D hD).1
  have hkey := hok.2.2.2
  have hsub : D.key.Subperm (D.members.map (·.label)) := by
    refine hkey.1.subperm (fun k hk => ?_)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hkey.2.1 k hk)
    have hmem := List.mem_of_find?_eq_some hm
    have hl := List.find?_some hm
    simp only [decide_eq_true_eq] at hl
    exact List.mem_map.mpr ⟨m, hmem, hl⟩
  have hlen := hsub.length_le
  simp only [List.length_map] at hlen
  have hsmall := hS.planned.hsmall
  have hmem : D.members.length ≤ largest := by
    by_contra hgt
    exact hsmall (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, D, hD, Or.inl (by omega)⟩))))
  have : largest = 2 ^ 20 := rfl
  omega

/-- The key places of an instance of a planned program are at most `largest` (`2^20`)
(`defKey_len_largest`). -/
theorem keyPlaces_len_largest {c : Ctx} (hS : Setup c A L) {j : Instance} {qs : List Place}
    (hp : keyPlaces c.prog j = some qs) : qs.length ≤ 2 ^ 20 := by
  unfold keyPlaces at hp
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp hp
  rw [FKeyed.mapM_length hm]
  exact defKey_len_largest hS hD

/-- The typed premises apply to every physical scan. The numerical bounds
are only needed when the operand is pinned. -/
theorem keyedScan_of_rooms (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hgs : ∀ ρ ∈ ps, GoodP w A ρ)
    {room : List Thunk → Prop}
    (rooms : 1 ≤ Room.κ w.ctx.prog → ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → room ts) :
    KeyedScan w ps R Φ l room := by
  obtain ⟨d, Γ, ns, pa, E, s, kps, hPl, hlT, hs, hk⟩ := keyed_listTy H hx hg
  refine ⟨fun j qs hq => keyPlaces_len_largest H.setup hq, fun v ts pin hv => ?_⟩
  have hm := (pin _).mpr rfl
  have hlen : ts.length ≤ pa.length :=
    (valTyW_elems (mayOut_ok H hm v rfl (not_rigid_of_asList hv) d Γ ns pa hPl _ hlT) hv).1
  have hpa : pa.length ≤ longest := occ_longest H.setup hPl.1
  have hlong : longest ≤ 2 ^ 30 := by decide
  exact ⟨by omega, keyedKP_of H hx hg hA hm hv, keyedLast_of H hx hg hA hgs hm hv,
    rooms (kappa_pos hk) v ts pin hv⟩

theorem keyedPrem_of_rooms (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hgs : ∀ ρ ∈ ps, GoodP w A ρ)
    {heap : eval.heap.Heap}
    (hmax : Usize.max = 2 ^ 64 - 1)
    (rooms : 1 ≤ Room.κ w.ctx.prog → ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts →
      heap.cells.val.length + (ts.map (elemGrow w.ctx.prog (repOf (hideR ps R)))).sum ≤ 2 ^ 58 ∧
      (ts.map (elemReads w.ctx.prog (repOf (hideR ps R)))).sum ≤ 2 ^ 56 ∧
      (ts.map fun t => (elemVals (repOf (hideR ps R)) t).length).sum ≤ 2 ^ 56) :
    KeyedPrem w heap ps R Φ l :=
  ⟨hmax, keyedScan_of_rooms H hx hg hA hgs rooms⟩

theorem keyedScan_of_plan (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hgs : ∀ ρ ∈ ps, GoodP w A ρ)
    {heap : eval.heap.Heap} {N : Nat}
    {cells base : Nat} (plan : w.ctx.prog.queryRoom A N cells base ≤ 2 ^ 29)
    (hcells : heap.cells.val.length ≤ base + Room.Hq w.ctx.prog A N cells)
    (hcount : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
      KeyedCount w.ctx.prog A N l ts (repOf (hideR ps R))) :
    KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR ps R))) :=
  keyedScan_of_rooms H hx hg hA hgs fun hk v ts pin hv =>
    KeyScanRoom.of_room plan hcells (hcount v ts ((pin _).mpr rfl) hv) hk

/-- **`KeyedPrem`** at a good `unique`/`index` place, from the world (`TS.Hyp`): the keys by
`largest`, the length of a list by its annotation (`longest`), `hKP` by `keyedKP_of`, the rooms by
`keyed_rooms_num` from the planner (`hroom` = `Planned.hroom`, `KeyedCount`, `hcells`), `hlast` by
`keyedLast_of`; left as premises: `hmax` (the platform), `hroom`, `hcount`, `hcells`. -/
theorem keyedPrem_of (H : Hyp w A L) {Φ : Ir.Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : GoodP w A ⟨Φ, x⟩) {ps : List Place}
    {R : Place → ARec} (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hgs : ∀ ρ ∈ ps, GoodP w A ρ)
    {heap : eval.heap.Heap} {N : Nat}
    (hmax : Usize.max = 2 ^ 64 - 1) (hroom : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hcount : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
      KeyedCount w.ctx.prog A N l ts (repOf (hideR ps R))) :
    KeyedPrem w heap ps R Φ l :=
  keyedPrem_of_rooms H hx hg hA hgs hmax fun hk v ts pin hv =>
    keyed_rooms_num hroom (hcount v ts ((pin _).mpr rfl) hv) hk hcells

end Typed

end Lemma.Link.QueryLists

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Link.QueryAStep

/-- **`KeyedErrPost`** at a good `unique`/`index` place: `keyedErrPost_holds` with `KeyedTyped` from
the world (`keyedTyped_of`). -/
theorem keyedErrPost_of_good (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR ps R)))) (hgπ : GoodP w A ⟨Φ, x⟩) :
    KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩ :=
  keyedErrPost_holds hraise E hxb hp hl K (keyedTyped_of E.H (keyed_hx hxb) hgπ)

/-- **`KeyedPost` and `KeyedErrPost`** (premises of `astep_keyed_spec`) at a good
`unique`/`index` place, from the environment of `abstract_step` and the planner's premises
(`hmax`, `hroom` = `Planned.hroom`, `hcells`, `hcount` = `KeyedCount` at each list): `keyedPost_holds`
and `keyedErrPost_holds` with `keyedPrem_of` and `keyedTyped_of`. -/
theorem keyedPosts_of_good (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hmax : Usize.max = 2 ^ 64 - 1) (hroom : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hcount : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
      KeyedCount w.ctx.prog A N l ts (repOf (hideR ps R))) :
    KeyedPost ctx heap depths limit rr place lI more w ps ⟨Φ, x⟩ ∧
      KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩ := by
  have K := keyedPrem_of E.H (keyed_hx hxb) hgπ E.hA E.hg hmax hroom hcells hcount
  exact ⟨keyedPost_holds hraise E hxb hp hl K.scan, keyedErrPost_of_good hraise E hxb hp hl K.scan hgπ⟩

/-- A choice of an instance value has as many key places as `keyGrow` counts. -/
theorem choiceE_keyGrow {P : Program} {Rp : Place → ARep} {u : Value}
    {e : Instance × List Place × Bool} (h : choiceE P Rp u = some e) :
    e.2.1.length = keyGrow P u := by
  cases u with
  | inst j =>
    simp only [choiceE] at h
    cases hk : keyPlaces P j with
    | none => simp [hk] at h
    | some ps =>
      simp only [hk] at h
      split at h
      · cases h
        simp [keyGrow, hk]
      · cases h
  | _ => simp [choiceE] at h

/-- The flat row of the choices of an element: per instance value, the instance and its key
places. -/
theorem elemEs_flat_le (P : Program) (Rp : Place → ARep) (t : Thunk) :
    ((elemEs P Rp t).flatMap fun e : Instance × List Place × Bool =>
      (Value.inst e.1 :: e.2.1.map fun q => (Rp q).valuesR.headD (.bool false))).length ≤
      (elemVals Rp t).length + ((elemVals Rp t).map (keyGrow P)).sum := by
  unfold elemEs
  generalize elemVals Rp t = us
  induction us with
  | nil => simp
  | cons u us ih =>
    cases hc : choiceE P Rp u with
    | none =>
      simp only [List.filterMap_cons, hc, List.length_cons, List.map_cons, List.sum_cons]
      omega
    | some e =>
      have := choiceE_keyGrow hc
      simp only [List.filterMap_cons, hc, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_map, List.map_cons, List.sum_cons]
      omega

/-- **The flat row of `rows1`** without a cap on the choices: at most the instance values of the
elements and their key places. -/
theorem flat_rows1_le (P : Program) (Rp : Place → ARep) (ts : List Thunk) :
    (FKeyed.flat (rows1 P Rp ts)).length ≤ (ts.map fun t => (elemVals Rp t).length).sum +
      (ts.map fun t => ((elemVals Rp t).map (keyGrow P)).sum).sum := by
  rw [flat_rows1]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.length_append]
    simp only [List.map_cons, List.sum_cons]
    have := elemEs_flat_le P Rp t
    omega

/-- **The growth of `keyed` in the planner's numbers**: at a list counted by `KeyedCount` (an
occurrence `o` of `unique l`/`index l`), `keyedListGrow` is within `3 * rrOne o`, so within
`3 * rrmax`. -/
theorem keyedListGrow_le_rrmax {P : Program} {A : Annotations} {N : Nat} {l : Expr}
    {ts : List Thunk} {Rp : Place → ARep} (hκ : 1 ≤ Room.κ P) (hc : KeyedCount P A N l ts Rp) :
    keyedListGrow P Rp ts ≤ 3 * Room.rrmax P A N := by
  obtain ⟨o, ho, hoe, -, hlen, hei⟩ := hc
  have hk := rrOne_keyed P A N hoe
  have hm : o.rrOne P A N ≤ Room.rrmax P A N := Room.rrOne_le_rrmax ho
  have hkeys := keys_sum_le P Rp ts
  have hf := flat_rows1_le P Rp ts
  have hg := elemGrow_sum P Rp ts
  have hVE := Nat.mul_le_mul_left (Room.κ P) hei
  have hEK : Room.κ P * (o.kidW P A N 0).ei = (o.kidW P A N 0).ei * Room.κ P := Nat.mul_comm _ _
  have hei' : (o.kidW P A N 0).ei ≤ (o.kidW P A N 0).ei * Room.κ P := Nat.le_mul_of_pos_right _ hκ
  have hL : ts.length ≤ (1 + Room.κ P) * Room.len o.al :=
    le_trans hlen (Nat.le_mul_of_pos_left _ (by omega))
  have hL2 : (1 + Room.κ P) * ts.length ≤ (1 + Room.κ P) * Room.len o.al :=
    Nat.mul_le_mul_left _ hlen
  unfold keyedListGrow
  omega

/-! ## The local count of `keyed` (decision C) -/

/-- **The local count of `keyed` at a list `ts`**: per element its two cells and the row of the
one pick (the instance and at most `κ` key values), per instance value of an element its key
places (at most `κ`), and the two cells of the keyed value. -/
def keyedLocal (P : Program) (Rp : Place → ARep) (ts : List Thunk) : Nat :=
  (3 + Room.κ P) * ts.length + 2 + Room.κ P * (ts.map fun t => (elemVals Rp t).length).sum

/-- **`keyedListGrow` is within the local count.** -/
theorem keyedListGrow_le_local (P : Program) (Rp : Place → ARep) (ts : List Thunk) :
    keyedListGrow P Rp ts ≤ keyedLocal P Rp ts := by
  have hkeys := keys_sum_le P Rp ts
  have hg := elemGrow_sum P Rp ts
  have h3 : (3 + Room.κ P) * ts.length = 2 * ts.length + (1 + Room.κ P) * ts.length := by ring
  unfold keyedListGrow keyedLocal
  omega

/-- **Premise for LC**: at the occurrence `o` of the `unique l`/`index l` place, the
list `ts` has at most `o.L false` elements (the evidence fact `al.length ≤ al.total` gives it from
`Room.len o.al`), and the instance values of its elements are at most `ei` of the operand. -/
def KeyedLocalCount (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) (ts : List Thunk)
    (Rp : Place → ARep) : Prop :=
  ts.length ≤ o.L false ∧ (ts.map fun t => (elemVals Rp t).length).sum ≤ (o.kidW P A N 0).ei

/-- **The local count at an occurrence**: `keyedLocal` with the length and the instances of the
occurrence. -/
noncomputable def keyedOcc (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) : Nat :=
  (3 + Room.κ P) * o.L false + 2 + Room.κ P * (o.kidW P A N 0).ei

theorem keyedLocal_le_occ {P : Program} {A : Annotations} {N : Nat} {o : Room.Occ}
    {ts : List Thunk} {Rp : Place → ARep} (h : KeyedLocalCount P A N o ts Rp) :
    keyedLocal P Rp ts ≤ keyedOcc P A N o := by
  have h1 := Nat.mul_le_mul_left (3 + Room.κ P) h.1
  have h2 := Nat.mul_le_mul_left (Room.κ P) h.2
  unfold keyedLocal keyedOcc
  omega

/-- **`KeyedGrow`** at a good `unique`/`index` place, from the premises of `keyedPosts_of_good`:
`keyed` adds at most `3 * rrmax` cells (`keyedListGrow_le_rrmax` at each list). -/
theorem keyedGrow_of_good (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hmax : Usize.max = 2 ^ 64 - 1) (hroom : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hcount : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
      KeyedCount w.ctx.prog A N l ts (repOf (hideR ps R))) :
    KeyedGrow ctx heap limit rr place lI (3 * Room.rrmax w.ctx.prog A N) := by
  have K := keyedPrem_of E.H (keyed_hx hxb) hgπ E.hA E.hg hmax hroom hcells hcount
  obtain ⟨_, _, _, _, _, _, _, -, -, -, hk⟩ := keyed_listTy E.H (keyed_hx hxb) hgπ
  exact keyedGrow_holds hraise E hxb hp hl K.scan fun v ts pin hv =>
    keyedListGrow_le_rrmax (kappa_pos hk) (hcount v ts ((pin _).mpr rfl) hv)

end Lemma.Link.QueryLists
