module
public import Proofs.Query.RustWorldGlobalChildIn
public import Proofs.QueryRenameOpen
public import Proofs.QueryDemandReached
public import Proofs.QueryDemandWalk

/-! Part C9d of goal 5: the canonical instances of a global walk (`global_walk`). Each is an
instance that `AInstanceAt` reaches at a sited key whose roots are the first of the roots met with
their keys (`CanonInst`); the canonical child of `canonical_child` is one (`childOut_canon`); and
they are finitely many (`canonInsts_finite`), so a walk over distinct cells of them has at most
`instBound w` of them (`insts_length_le`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable

variable {w : World} {A : Annotations} {L : Limits}

/-- A table that extends `T` holds the roots that `T` holds (as `inT_prefix`). -/
theorem inT_pre {T T' : List Key} (hp : T <+: T') {R : Key} (h : InT w T R) : InT w T' R := by
  obtain ⟨x, hx, hk⟩ := h
  exact ⟨x, hp.subset hx, hk⟩

/-- A table that extends `T` keeps the representatives of the classes in `T` (as `firstMet_prefix`). -/
theorem firstMet_pre {T T' : List Key} (hp : T <+: T') {R : Key} (h : InT w T R) :
    firstMet w T' R = firstMet w T R := by
  obtain ⟨U, rfl⟩ := hp
  exact firstMet_find (find_append (firstMet_met h))

/-- An instance of a global walk: `AInstanceAt` reaches it at its path, a sited key. -/
def WalkInst (w : World) (I : Instance) : Prop :=
  (∃ rs, AInstanceAt w I.path I rs) ∧ Sited w I.path

/-- A root is at its own length. -/
theorem innermost_root {R : Key} {dd : Nat} (h : IsRoot w R dd) : Innermost R R.length := by
  refine Or.inr ⟨(rootAt_of_prefix h (List.prefix_refl R)).1, fun n hn => ?_⟩
  obtain ⟨-, -, -, hp⟩ := hn
  have := (List.getElem?_eq_some_iff.mp hp).1
  omega

/-- The roots that the edges `es` of a walk in the heap spell for a first root (`Spells` over the
keys of the edges). -/
inductive SpellsH (heap : eval.heap.Heap) (es : List (Usize × Usize × Usize)) : Key → Key → Prop
    where
  | nil : SpellsH heap es [] []
  | edge {F rel T C : Key} {e : Usize × Usize × Usize} (h : SpellsH heap es F C) (he : e ∈ es)
      (h1 : PathRep heap e.1.val F) (h2 : PathRep heap e.2.1.val rel)
      (h3 : PathRep heap e.2.2.val T) : SpellsH heap es T (C ++ rel)

theorem spellsH_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {es es' : List (Usize × Usize × Usize)} (hs : ∀ e ∈ es, e ∈ es') {F C : Key}
    (h : SpellsH heap es F C) : SpellsH heap' es' F C := by
  induction h with
  | nil => exact .nil
  | edge _ hm h1 h2 h3 ih =>
    exact .edge ih (hs _ hm) (gv_pathRep_ext he h1) (gv_pathRep_ext he h2) (gv_pathRep_ext he h3)

/-- **The canonical child of a step from an instance at `Kp` whose innermost root `F` the edges
spell has its innermost root spelled**: with no deeper root, the parent's; else the first root met
of the class of the child's root, spelled by the edge of the step. -/
theorem childOut_spelled {nodes : List ir.program.Node} {T0 T' : List Key} (hT : T0 <+: T')
    (hGM : GoodMet w T') {Kp F C : Key} (hFi : Innermost Kp F.length) (hFc : F <+: Kp)
    {heap : eval.heap.Heap} {es : List (Usize × Usize × Usize)} (hsp : SpellsH heap es F C)
    {I : Instance}
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {ci : Usize} {e : Option (Usize × Usize × Usize)} (hco : ChildOut nodes w T0 Kp I heap (ci, e))
    (hed : ∀ x, e = some x → x ∈ es) :
    ∃ J F' C', InstanceRep nodes heap ci.val J ∧ Innermost J.path F'.length ∧ F' <+: J.path ∧
      SpellsH heap es F' C' := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := hco
  have hpb : pb = F.length := innermost_unique hp hFi
  subst hpb
  have hKI : Kp <+: I.path := by
    rcases hstep with ⟨n, he⟩ | ⟨l, j, he⟩ <;> rw [he] <;> exact List.prefix_append _ _
  have hFI : F <+: I.path := hFc.trans hKI
  have hIt : I.path.take F.length = F := (List.prefix_iff_eq_take.mp hFI).symm
  by_cases hle : cb ≤ F.length
  · obtain ⟨-, hi⟩ := h1 hle
    have hcb : cb = F.length := by
      refine le_antisymm hle ?_
      rcases hFi with ⟨h0, -⟩ | ⟨hr, -⟩
      · omega
      · have hnK : F.length ≤ Kp.length := hr.le_length
        have hr' : RootAt I.path F.length := by
          rcases hstep with ⟨n, he⟩ | ⟨l, j, he⟩ <;> rw [he] <;> exact (rootAt_append hnK).mpr hr
        exact innermost_max hc hr'
    subst hcb
    exact ⟨I, F, C, hi, hc, hFI, hsp⟩
  · have hlt : F.length < cb := by omega
    obtain ⟨hInT, hi, a, b, c, hx, ha, hb, hc'⟩ := h2 hlt
    obtain ⟨-, hcbl, -⟩ := child_root hstep hp hc hlt
    have hRI : I.path.take cb = I.path := by rw [hcbl, List.take_length]
    rw [hRI] at hInT hi hc'
    rw [hIt] at ha
    set F'' := firstMet w T0 I.path with hF''
    have hmem : F'' ∈ T' := by
      have hf := firstMet_met hInT
      exact hT.subset (List.mem_of_find?_eq_some hf)
    obtain ⟨⟨dd, hR⟩, -, -⟩ := hGM F'' hmem
    have hJ : ∃ J, InstanceRep nodes heap ci.val J ∧ J.path = F'' := by
      by_cases hfx : F'' = I.path
      · simp only [hfx, ↓reduceIte] at hi
        exact ⟨I, hi, hfx.symm⟩
      · simp only [hfx, ↓reduceIte] at hi
        exact ⟨_, hi, by rw [rI_path, swap_root]⟩
    obtain ⟨J, hJr, hJp⟩ := hJ
    refine ⟨J, F'', C ++ (I.path.drop F.length).take (cb - F.length), hJr, ?_, ?_, ?_⟩
    · rw [hJp]; exact innermost_root hR
    · rw [hJp]
    · exact .edge hsp (hed _ hx) ha hb hc'

/-- **The canonical child of `canonical_child` is an instance of the walk whose roots are first**,
when the child is one (`ChildIn`) and the roots of its parent are first. -/
theorem childOut_canon {nodes : List ir.program.Node} (E : Env w A L) {T0 T' : List Key}
    (hT : T0 <+: T') (hGM : GoodMet w T') {Kp : Key} (hfxP : RootsFirst w T' Kp) {I : Instance} {rs : List Place}
    (hai : AInstanceAt w I.path I rs) (hsI : Sited w I.path)
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {heap : eval.heap.Heap} {ci : Usize} {e : Option (Usize × Usize × Usize)}
    (hco : ChildOut nodes w T0 Kp I heap (ci, e)) :
    ∃ J, InstanceRep nodes heap ci.val J ∧ WalkInst w J ∧ RootsFirst w T' J.path := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := hco
  by_cases hle : cb ≤ pb
  · obtain ⟨-, hi⟩ := h1 hle
    refine ⟨I, hi, ⟨⟨rs, hai⟩, hsI⟩, fun n hn => ?_⟩
    have hncb := innermost_max hc hn
    have hnK : n ≤ Kp.length := by
      rcases hp with ⟨rfl, -⟩ | ⟨hr, -⟩
      · omega
      · exact le_trans (by omega) hr.le_length
    have hroot : RootAt Kp n ∧ I.path.take n = Kp.take n := by
      rcases hstep with ⟨m, he⟩ | ⟨l, j, he⟩
      · rw [he] at hn ⊢
        exact ⟨(rootAt_append hnK).mp hn, List.take_append_of_le_length hnK⟩
      · rw [he] at hn ⊢
        exact ⟨(rootAt_append hnK).mp hn, List.take_append_of_le_length hnK⟩
    rw [hroot.2]
    exact hfxP n hroot.1
  · have hlt : pb < cb := by omega
    obtain ⟨hInT, hi, -⟩ := h2 hlt
    obtain ⟨hrR, hcbl, hsh⟩ := child_root hstep hp hc hlt
    have hRI : I.path.take cb = I.path := by rw [hcbl, List.take_length]
    obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsI hrR
    rw [hRI] at hIsR hInT hi
    rw [← firstMet_pre hT hInT] at hi
    have hfm := firstMet_met (inT_pre hT hInT)
    have hshort : ∀ n, RootAt I.path n → n < I.path.length →
        T'.find? (fun y => decide (SameKey w (I.path.take n) y)) = some (I.path.take n) := by
      intro n hn hlt'
      obtain ⟨hk, he⟩ := hsh n hn (by omega)
      rw [he]
      exact hfxP n hk
    by_cases hrep : firstMet w T' I.path = I.path
    · rw [hrep] at hi hfm
      simp only [↓reduceIte] at hi
      refine ⟨I, hi, ⟨⟨rs, hai⟩, hsI⟩, fun n hn => ?_⟩
      by_cases hnl : n < I.path.length
      · exact hshort n hn hnl
      · have : n = I.path.length := le_antisymm hn.le_length (by omega)
        subst this
        rw [List.take_length]
        exact hfm
    · simp only [hrep, ↓reduceIte] at hi
      set R' := firstMet w T' I.path with hR'
      have hch := firstMet_choice E (goodMet_roots hGM)
      have hOne : OneClass w I.path R' dd := hch.rep _ dd hIsR
      have hI : I = .mk dd I.path [] := root_inst E.hyp hIsR E.openKey hai
      have hJ : rI (swapK I.path R') I = .mk dd R' [] := by
        have h0 : ∀ p, I = .mk dd p [] → rI (swapK p R') I = .mk dd R' [] := by
          rintro p rfl
          simp only [rI, rArgs, Instance.mk.injEq, true_and, and_true]
          exact swap_root
        exact h0 _ hI
      rw [hJ] at hi
      obtain ⟨rs2, hai2⟩ := hOne.reached.mp ⟨rs, by rw [← hI]; exact hai⟩
      have hsR : Sited w (R' ++ []) := sited_shift E hOne.symm (by simpa using hsI)
      simp only [List.append_nil] at hsR
      have hmem : R' ∈ T' := List.mem_of_find?_eq_some hfm
      have hsk : SameKey w I.path R' := (firstMet_spec (goodMet_roots hGM) hIsR).2
      refine ⟨.mk dd R' [], hi, ⟨⟨rs2, hai2⟩, hsR⟩, fun n hn => ?_⟩
      simp only [Instance.path] at hn ⊢
      by_cases hnl : n < R'.length
      · exact (hGM R' hmem).2.2 n hn hnl
      · have : n = R'.length := le_antisymm hn.le_length (by omega)
        subst this
        show T'.find? (fun y => decide (SameKey w (R'.take R'.length) y)) = some (R'.take R'.length)
        rw [List.take_length, ← sameKey_pred hsk]
        exact hfm

/-! ## The canonical instances are finitely many -/

/-- The instances of the walks of a world. -/
def WalkInsts (w : World) : Set Instance := {I | WalkInst w I}

theorem walkInsts_finite (E : Env w A L) : (WalkInsts w).Finite := by
  refine ((chains_finite E (QueryDepthW.Rank.finCBound w)).image (fun x => x.2.1)).subset ?_
  rintro I ⟨⟨rs, hai⟩, hs⟩
  refine ⟨(I.path, I, rs), ⟨hai, ?_, hs⟩, rfl⟩
  exact chain_len E hai fun r hr => ((chain_good E hai hs).2.2.2 r hr).1

/-- The bound on the instances of a global walk: the number of instances of the walks. -/
noncomputable def instBound (w : World) : Nat := Nat.card (WalkInsts w)

/-- **Distinct cells of instances of the walks are at most `instBound w`** (`WfHeap`: one cell per
instance). -/
theorem insts_length_le {nodes : List ir.program.Node} (E : Env w A L) {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {insts : List Usize} (hnd : insts.Nodup)
    (h : ∀ i ∈ insts, ∃ J, InstanceRep nodes heap i.val J ∧ WalkInst w J) :
    insts.length ≤ instBound w := by
  have hfin := walkInsts_finite E
  have h' : ∀ i : Usize, ∃ J : Instance, i ∈ insts → InstanceRep nodes heap i.val J ∧ WalkInst w J :=
    fun i => by
      by_cases hi : i ∈ insts
      · obtain ⟨J, hJ⟩ := h i hi
        exact ⟨J, fun _ => hJ⟩
      · exact ⟨.mk 0 [] [], fun h => absurd h hi⟩
  choose f hf' using h'
  have hf : ∀ i ∈ insts, InstanceRep nodes heap i.val (f i) ∧ WalkInst w (f i) := fun i hi =>
    hf' i hi
  have hinj : Set.InjOn f (insts.toFinset : Set Usize) := by
    intro a ha b hb hab
    have h1 := (hf a (by simpa using ha)).1
    have h2 := (hf b (by simpa using hb)).1
    rw [hab] at h1
    exact UScalar.eq_of_val_eq (hw.2.2.2.2.2.1 _ _ _ h1 h2)
  have hsub : insts.toFinset.image f ⊆ hfin.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hfin.mem_toFinset.mpr (hf i (by simpa using hi)).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd] at hcard
  unfold instBound
  rw [_root_.Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  exact hcard

/-- The instances of an index of a walk are distinct. -/
theorem instIndex_nodup {insts : List Usize} {index : eval.table.KeyTable}
    (h : InstIndex insts index) : insts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha := h.2.2.1 a.val _ (List.getElem?_eq_getElem a.isLt)
  have hb := h.2.2.1 b.val _ (List.getElem?_eq_getElem b.isLt)
  have hab' : insts[a.val] = insts[b.val] := hab
  rw [hab'] at ha
  rw [ha] at hb
  exact Fin.ext (Option.some.inj hb)

/-! ## What a walked instance demands -/

section Dem

open Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
  {units : List (Usize × Usize × Usize)} {leads : List Bool}

/-- **The place of an application of a walked instance that leads to a unit is demanded by the
global walk** (`WalkDem.app`, by `named_of_lead`). -/
theorem globalDem_of_app (E : Env w A L)
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ [])
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {I : Instance} (hI : WalkInst w I) {n : Nat} {σ : Place}
    (hl : AppliesLead w leads I.definition n) (hσ : AppPlace w I n σ) : GlobalDem w d l σ := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨⟨rs0, hpar⟩, q0, dd, hm0, hs0⟩ := hI
  have hMS := (region_inst (aInst_region E hpar ⟨q0, dd, hm0, hs0⟩).1).1
  have hdd : dd = I.definition := hMS q0 hm0 dd hs0
  subst hdd
  obtain ⟨la, f, args, happ, hlf⟩ := hl
  obtain ⟨l', e, happ', rfl⟩ := hσ
  rw [happ] at happ'
  simp only [Option.some.injEq, Prod.mk.injEq] at happ'
  obtain ⟨rfl, rfl⟩ := happ'
  have hq : w.ctx.evidence.site (q0 ++ [.application n]) = some f :=
    (hsr _ _).mpr (.app ((hsr q0 _).mp hs0) ⟨la, happ⟩)
  obtain ⟨fu, hfu, hto⟩ := named_of_lead hok hall hu hne hleads hlf (matches_app hm0 n) hq
  exact ⟨fu, hfu, .app hpar hto happ⟩

/-- **A place that the rows of a member walked of a walked instance demand is demanded by the
global walk** (`WalkDem.list`, `WalkDem.elem`, at the position `1`, by `named_of_lead`). -/
theorem globalDem_of_row (E : Env w A L)
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ [])
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {I : Instance} (hI : WalkInst w I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D) {atSite : Bool} {mm : MemberDecl}
    (hmm : GMemAt leads atSite D D.members.length mm) {σ : Place} (hσ : RowDem w I mm.label σ) :
    GlobalDem w d l σ := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨⟨rs0, hpar⟩, q0, dd, hm0, hs0⟩ := hI
  have hMS := (region_inst (aInst_region E hpar ⟨q0, dd, hm0, hs0⟩).1).1
  have hdd : dd = I.definition := hMS q0 hm0 dd hs0
  subst hdd
  obtain ⟨mi, -, hmi, hgo⟩ := hmm
  have hmem := member_of_memGo hmi hgo
  obtain ⟨-, ⟨fr, hty, hlf, hgv⟩, -⟩ := hgo
  obtain ⟨D', m, hD', hm, hrr, hσ⟩ := hσ
  rw [hD] at hD'
  cases hD'
  rw [hmem] at hm
  cases hm
  have hq : w.ctx.evidence.site (q0 ++ [.label mm.label, .position 1]) = some fr :=
    (hsr _ _).mpr (.row ((hsr q0 _).mp hs0) hD hmem hgv hty (le_refl 1))
  have hmJ : Key.Matches (I.path ++ [.label mm.label, .position 1])
      (q0 ++ [.label mm.label, .position 1]) :=
    List.rel_append hm0 (.cons rfl (.cons rfl .nil))
  obtain ⟨fu, hfu, hto⟩ := named_of_lead hok hall hu hne hleads hlf hmJ hq
  rcases hσ with rfl | ⟨e, Ψ, hel, rfl⟩
  · exact ⟨fu, hfu, .list hpar hto hD hmem hrr⟩
  · exact ⟨fu, hfu, .elem hpar hto hD hmem hrr hel⟩

end Dem

end Lemma.Link.QueryWorld
