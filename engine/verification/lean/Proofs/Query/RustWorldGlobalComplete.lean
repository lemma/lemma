module
public import Proofs.Query.RustWorldGlobalSound
public import Proofs.Room.U8AppAgree

/-! Part C9d of goal 5: toward the completeness of a finished global walk (`GlobalRead ->
GlobalsHold`). A step of the model from a walked instance (at an application that leads to a unit,
or at a row of a member walked) is a step that the walk recorded, and the canonical id of every
place it reads is in the set of the step (`walked_complete`): `global_children` gives every such
child with the place read (`GCOk`), the places it reads are finished (`ReadsFin`), so decided, and
`canonical_ids` keeps their canonical ids (`StepOut`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {w : World} {A : Annotations} {L : Limits}

/-- A step of the model from the instance `I` of the definition `D` to `J` reading `ρ` that the walk
takes: at an application whose definition leads to a unit (`AppliesLead`), reading its place, or at
a row of a member walked (`GMemAt`), reading what the way through the row reads (`RowRd`). -/
def WalkStep (w : World) (leads : List Bool) (D : Definition) (I J : Instance) (ρ : Place) : Prop :=
  (∃ n, AppliesLead w leads I.definition n ∧ AppOf w I n J ∧ AppPlace w I n ρ) ∨
  ∃ mm, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D D.members.length mm ∧
    RowRd w I mm.label none (fun _ => False) J ρ

/-- **Every step of the model from a walked instance is a step of the walk, and the canonical id of
every place it reads is in the set of the step**: the step `st` from the index `j` has the canonical
child of `J` at its target (`ChildOut`), and its set holds an id `y` of the canonical place of `ρ`
(`canonOf`, along swaps of roots of one class), where `canonicalize` ends under roots met that `T`
extends (`Done`). -/
theorem walked_complete {nodes : List ir.program.Node} {leads : List Bool}
    {units : List (Usize × Usize × Usize)} {T : List Key} {heap : eval.heap.Heap} {ps : List Place}
    {insts : List Usize} {gedges : List (Usize × Usize × Usize)} {j : Usize}
    {mine : eval.query.table.IdSet} {news : List (Usize × Usize × eval.query.table.IdSet)}
    (hW : Walked nodes w leads units T heap ps insts gedges j mine news) :
    ∃ ci I D, insts[j.val]? = some ci ∧ InstanceRep nodes heap ci.val I ∧ WalkInst w I ∧
      w.ctx.prog.definitions[I.definition]? = some D ∧
      ∀ J ρ, WalkStep w leads D I J ρ →
        ∃ c : Nat, ∃ st, news[c]? = some st ∧ st.1 = j ∧
          (∃ T0 ci' e, T0 <+: T ∧ ChildOut nodes w T0 I.path J heap (ci', e) ∧
            insts[st.2.1.val]? = some ci' ∧ ∀ x, e = some x → x ∈ gedges) ∧
          ∃ ys, IdSetRep st.2.2 ys ∧ ∃ y ∈ ys, ∃ ks T1, T1 <+: T ∧ SwapsOk w ks ρ ∧
            ps[y]? = some (canonOf ks ρ) ∧ Done w T1 ρ (canonOf ks ρ) := by
  obtain ⟨ci, I, D, W1, heap1, ps1, chs, h1, h2, h3, h4, h5, h6, -, -,
    ⟨-, hrf, hgch, happc, hrowc, -⟩, ⟨T1, hT1, hcf, hcW⟩, hnl, h11⟩ := hW
  refine ⟨ci, I, D, h1, h2, h3, h4, fun J ρ hs => ?_⟩
  have hy : ∃ y ∈ chs, InstanceRep nodes heap1 y.«instance».val J ∧ Holds ps1 y.reads ρ := by
    rcases hs with ⟨n, hal, hao, hap⟩ | ⟨mm, hmm, hrd⟩
    · obtain ⟨l0, e0, hev, -, hJp⟩ := id hao
      obtain ⟨e, hem, he1, he2⟩ :=
        app_entry_any hcW.agree.prog hcW.agree.tables I.definition n l0 e0 hev
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hem
      obtain ⟨y, hym, hyJ⟩ := happc k e (List.getElem?_eq_some_iff.mp hk).1 hk he1
        (he2 ▸ hal) J (he2 ▸ hao)
      refine ⟨y, hym, hyJ, ?_⟩
      rcases hgch y hym with ⟨J', n', hJ', -, ⟨-, -, -, -, hJp'⟩, hpl⟩ | ⟨mm, -, J', hJ', hro, -⟩
      · have hJJ : J' = J := Lists.instanceFun hJ' J hyJ
        subst hJJ
        rw [hJp] at hJp'
        have hn : n' = n := by simpa using hJp'.symm
        subst hn
        exact (hpl ρ).mpr hap
      · have hJJ : J' = J := Lists.instanceFun hJ' J hyJ
        subst hJJ
        obtain ⟨-, -, -, -, -, -, -, -, jj, hp, -⟩ := hro
        rw [hJp] at hp
        have := congrArg List.length hp
        simp at this
    · exact hrowc mm J ρ hmm hrd
  obtain ⟨y, hym, hyJ, x, hx, hpx⟩ := hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hym
  have hcl : c < news.length := by rw [hnl]; exact (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨st, hst⟩ : ∃ st, news[c]? = some st := ⟨_, List.getElem?_eq_getElem hcl⟩
  obtain ⟨ch, hch, hso⟩ := h11 c st hst
  rw [hc] at hch
  cases hch
  obtain ⟨hst1, J0, xs, hJ0, hxs, ⟨T0, ci', e, hT0, hco, hci', hed⟩, ys, hys, hyse⟩ := hso
  have hJJ : J = J0 := Lists.instanceFun (gv_instanceRep_ext h5 hyJ) J0 hJ0
  subst hJJ
  obtain ⟨j', hj'⟩ := hcf.2 x (hrf y hym x hx)
  obtain ⟨π, ks, hπ, hks, hcan, hdone⟩ := hcf.1 x j' hj'
  rw [hpx] at hπ
  cases hπ
  refine ⟨c, st, hst, hst1, ⟨T0, ci', e, hT0, hco, hci', hed⟩, ys, hys, j'.val,
    (hyse _).mpr ⟨x, by rw [← idsOf_eq hxs]; exact hx, j', hj', rfl⟩, ks, T1, hT1, hks,
    getElem?_of_prefix h6 hcan, hdone⟩

/-! ## The canonical place of a place a step of a canonical instance reads -/

/-- A place of the region `K` is at a key of `K`. -/
theorem oP_path {K : Key → Prop} {π : Place} (h : oP K π) : K (Place.path π) := by
  obtain ⟨⟨i, bs, ps'⟩, e⟩ := π
  exact oI_path K h.1

/-- **A root on a shorter prefix of a key one part below `K` is a root on `K`.** -/
theorem rootAt_le_of_step {K x P : Key}
    (hx : (∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k])
    (hP : P <+: K ++ x) (hl : P.length < (K ++ x).length) {n : Nat} (hn : RootAt P n) :
    n ≤ K.length := by
  by_contra hlt
  obtain ⟨h2, l', -, hp'⟩ := hn
  have hnP : n ≤ P.length := by
    have := (List.getElem?_eq_some_iff.mp hp').1
    omega
  obtain ⟨t, ht⟩ := hP
  rw [← List.getElem?_append_left (l₂ := t) (by omega), ht,
    List.getElem?_append_right (by omega)] at hp'
  rcases hx with ⟨m, rfl⟩ | ⟨l0, k0, rfl⟩
  · simp at hl
    omega
  · simp at hl
    have h0 : n - 1 - K.length = 0 := by omega
    rw [h0] at hp'
    simp at hp'

/-- The roots of a shorter prefix of a key one part below `K` are roots of `K`, with the same
parts. -/
theorem rootAt_of_step {K x P : Key}
    (hx : (∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k])
    (hP : P <+: K ++ x) (hl : P.length < (K ++ x).length) {n : Nat} (hn : RootAt P n) :
    RootAt K n ∧ P.take n = K.take n := by
  have hnK := rootAt_le_of_step hx hP hl hn
  have hnP : n ≤ P.length := by
    obtain ⟨-, l', -, hp'⟩ := hn
    have := (List.getElem?_eq_some_iff.mp hp').1
    omega
  have htk : P.take n = K.take n := by
    obtain ⟨t, ht⟩ := hP
    have : (P ++ t).take n = (K ++ x).take n := by rw [ht]
    rwa [List.take_append_of_le_length hnP, List.take_append_of_le_length hnK] at this
  refine ⟨?_, htk⟩
  have e1 : P = P.take n ++ P.drop n := (List.take_append_drop n P).symm
  have e2 : K = K.take n ++ K.drop n := (List.take_append_drop n K).symm
  have h1 : RootAt (P.take n) n := by
    rw [e1] at hn
    exact (rootAt_append (by simp; omega)).mp hn
  rw [htk] at h1
  rw [e2]
  exact (rootAt_append (by simp; omega)).mpr h1

/-- **`canonicalize` leaves a place whose roots are their own first roots as it is.** -/
theorem loop_fixed {T : List Key} {s s' : Nat} {π π' : Place} (h : Loop w T s π s' π')
    (hfx : ∀ n, RootAt (Place.path π) n → InT w T ((Place.path π).take n) →
      firstMet w T ((Place.path π).take n) = (Place.path π).take n) : π' = π := by
  induction h with
  | refl => rfl
  | @step s0 n s1 π0 π1 hf _ hin _ _ ih =>
    have he := hfx n hf.1 hin
    have hn : next (firstMet w T) ((Place.path π0).take n) π0 = π0 := by
      unfold next
      simp [he]
    rw [hn] at ih
    exact ih hfx

/-- **The canonical place of a place that a step of a canonical instance `c` reads is the place
itself, and its innermost root is that of `c`**: the place is at a shorter prefix of the key of the
child (`aInst_closed`), below the innermost root `F` of `c` or a root `C` of its class, so below `F`
(`incomparable`); its roots are those of `c`, first in the roots met (`RootsFirst`), so
`canonicalize` swaps none (`loop_fixed`). -/
theorem canon_step_read {T T1 : List Key} (hT1 : T1 <+: T) {c : Instance} {F C : Key}
    (hFi : Innermost c.path F.length) (hFc : F <+: c.path)
    (hcls : (F = [] ∧ C = []) ∨ ∃ dd, OneClass w C F dd) (hRF : RootsFirst w T c.path)
    {x : Key} (hx : (∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k])
    {ρc : Place} (hsp : SPre (c.path ++ x) (Place.path ρc)) (hb : Below F C (Place.path ρc))
    {π : Place} (hd : Done w T1 ρc π) :
    π = ρc ∧ Innermost (Place.path ρc) F.length ∧ (Place.path ρc).take F.length = F := by
  have hroot : ∀ n, RootAt (Place.path ρc) n →
      RootAt c.path n ∧ (Place.path ρc).take n = c.path.take n :=
    fun n hn => rootAt_of_step hx hsp.1 hsp.2 hn
  have hFP : F <+: Place.path ρc := by
    rcases hcls with ⟨rfl, rfl⟩ | ⟨dd, hc⟩
    · exact List.nil_prefix
    · rcases hb with hb | hb
      · exact hb
      · have hFx : F <+: c.path ++ x := hFc.trans (List.prefix_append _ _)
        have hCx : C <+: c.path ++ x := hb.trans hsp.1
        rcases incomparable hc with rfl | ⟨h1, h2⟩
        · exact hb
        · rcases List.prefix_or_prefix_of_prefix hCx hFx with h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
  have htake : (Place.path ρc).take F.length = F := (List.prefix_iff_eq_take.mp hFP).symm
  have hcF : c.path.take F.length = F := (List.prefix_iff_eq_take.mp hFc).symm
  refine ⟨?_, ?_, htake⟩
  · obtain ⟨s, hl, -⟩ := hd
    refine loop_fixed hl fun n hn hin => ?_
    obtain ⟨hn', hte⟩ := hroot n hn
    rw [hte] at hin ⊢
    rw [← firstMet_pre hT1 hin]
    exact firstMet_find (hRF n hn')
  · rcases hFi with ⟨h0, hnone⟩ | ⟨hr, hmax⟩
    · exact Or.inl ⟨h0, fun n' hn' => hnone n' (hroot n' hn').1⟩
    · refine Or.inr ⟨?_, fun n' hn' => hmax n' (hroot n' hn').1⟩
      have e1 : c.path = F ++ c.path.drop F.length := by
        conv_lhs => rw [← List.take_append_drop F.length c.path]
        rw [hcF]
      have e2 : Place.path ρc = F ++ (Place.path ρc).drop F.length := by
        conv_lhs => rw [← List.take_append_drop F.length (Place.path ρc)]
        rw [htake]
      rw [e1] at hr
      rw [e2]
      exact (rootAt_append (le_refl _)).mpr ((rootAt_append (le_refl _)).mp hr)

/-- **A place that `Globals` stands for**: a place of its places, at its innermost root `F` spelled
for `C`, swapped. -/
theorem globalsHold_of {ps : List Place} {P : List Nat} {Es : List (Key × Key × Key)} {y : Nat}
    (hy : y ∈ P) {π : Place} (hps : ps[y]? = some π) {F C : Key}
    (hInn : Innermost (Place.path π) F.length) (htake : (Place.path π).take F.length = F)
    (hsp : Spells Es F C) {ρ : Place} (hρ : ρ = rP (swapK F C) π) : GlobalsHold ps P Es ρ :=
  ⟨y, hy, π, F.length, C, hps, hInn, by rw [htake]; exact hsp, by rw [htake]; exact hρ⟩

end Lemma.Link.QueryWorld
