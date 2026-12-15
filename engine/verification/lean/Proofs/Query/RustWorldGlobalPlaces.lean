module
public import Proofs.Query.RustWorldGlobalEnd

/-! Part C9d of goal 5: the places of a finished global walk that the closure of the machine reads
(`PlacesWf`, C10a). Every place of an own set or of a step of the walk is a place whose roots are
the first of the roots met (`RootsFirst`) and whose innermost root the edges of the walk spell: an
own place is at its instance (`OwnAt`), whose innermost root the edges spell (`TourInv`); a place a
step reads is at a shorter prefix of the child's key and below the innermost root of its instance
(`aInst_closed`, `Region`, `aRel_ren`), so it is its own canonical place with that innermost root
(`canon_step_read`). Two consequences for the machine: a decided id of such a place is canonical
(`placesWf_canon`), and its innermost root is fixed (`placesWf_fixed`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The edges of the heap spell what the edges of the keys spell -/

theorem spells_of_spellsH {heap : eval.heap.Heap} {es : List (Usize × Usize × Usize)}
    {Es : List (Key × Key × Key)}
    (hEs : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      es Es) {F C : Key} (h : SpellsH heap es F C) : Spells Es F C := by
  induction h with
  | nil => exact .nil
  | @edge F rel T C e _ hm h1 h2 h3 ih =>
    obtain ⟨k, hk, hk1, hk2, hk3⟩ := forall₂_mem_left hEs hm
    have e1 := pathRep_fun h1 hk1
    have e2 := pathRep_fun h2 hk2
    have e3 := pathRep_fun h3 hk3
    have hkv : k = (F, rel, T) := by
      obtain ⟨k1, k2, k3⟩ := k
      simp only at e1 e2 e3
      rw [e1, e2, e3]
    exact .edge ih (hkv ▸ hk)

/-! ## The places a step of a canonical instance reads -/

/-- **A place a step of a walked instance reads is its own canonical place, at the innermost root
of the instance**: the step is at an application (the place of the application, at the instance)
or at a row of a member walked (the list, at the instance, or a place forcing the element, at a
shorter prefix of the row's key and below the innermost root of the instance). -/
theorem gchild_read_canon (E : Env w A L) {nodes : List ir.program.Node} {leads : List Bool}
    {atSite : Bool} {D : Definition} {I : Instance} (hWI : WalkInst w I) {T T1 : List Key}
    (hT1 : T1 <+: T) (hRF : RootsFirst w T I.path) {F : Key} (hFi : Innermost I.path F.length)
    (hFc : F <+: I.path) {heap : eval.heap.Heap} {ps : List Place}
    {y : eval.query.world.Reached} (hg : GChild nodes w leads atSite D I heap ps y) {π : Place}
    (hπ : Holds ps y.reads π) {π' : Place} (hd : Done w T1 π π') :
    π' = π ∧ Innermost (Place.path π) F.length ∧ (Place.path π).take F.length = F ∧
      RootsFirst w T (Place.path π) := by
  obtain ⟨⟨rsC, hcway⟩, hsc⟩ := hWI
  have hIt : I.path.take F.length = F := (List.prefix_iff_eq_take.mp hFc).symm
  -- the innermost root is a root, of one class with itself
  have hRt : F ≠ [] → RootAt I.path F.length := fun hF0 => by
    rcases hFi with ⟨h0, -⟩ | ⟨hr, -⟩
    · exact absurd (List.length_eq_zero_iff.mp h0) hF0
    · exact hr
  have hcls1 : F ≠ [] → ∃ dd, OneClass w F F dd := fun hF0 => by
    obtain ⟨⟨dd, hR⟩, -, -⟩ := globalRoot_good E hcway hsc (hRt hF0)
    rw [hIt] at hR
    exact ⟨dd, ⟨hR, hR, rfl, Iff.rfl⟩⟩
  have hcls : (F = [] ∧ F = []) ∨ ∃ dd, OneClass w F F dd := by
    by_cases hF0 : F = []
    · exact Or.inl ⟨hF0, hF0⟩
    · exact Or.inr (hcls1 hF0)
  -- the step and the facts of the place read
  obtain ⟨x, hx, hsp, hb⟩ : ∃ x : Key,
      ((∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k]) ∧
      SPre (I.path ++ x) (Place.path π) ∧ Below F F (Place.path π) := by
    rcases hg with ⟨J, n, -, -, -, hpl⟩ | ⟨mm, -, J, -, -, hrd⟩
    · obtain ⟨l0, e0, -, rfl⟩ := (hpl π).mp hπ
      have hp : Place.path ⟨I.frameOf l0, e0⟩ = I.path := by
        cases l0 <;> rfl
      refine ⟨[.application n], Or.inl ⟨n, rfl⟩, ?_, Or.inl (hp ▸ hFc)⟩
      rw [hp]
      exact ⟨List.prefix_append _ _, by simp⟩
    · obtain ⟨D', m, t, hD', hm, hr, hel, hfo, ⟨k, hJp, -⟩, hρ⟩ := hrd π hπ
      have hA : ARel w I.path I (I.path ++ [.label mm.label, .position k]) J
          ([] ++ [⟨I.frame mm.label, m.expr⟩] ++ t.reads) :=
        ARel.row ARel.base hD' hm hr hel hfo (by rw [hJp, List.append_assoc]; rfl)
      have hmem : π ∈ [] ++ [⟨I.frame mm.label, m.expr⟩] ++ t.reads := by
        rcases hρ with h | h | h
        · exact h.elim
        · rw [h]; simp
        · simp [h]
      have hsp : SPre (I.path ++ [.label mm.label, .position k]) (Place.path π) :=
        oP_path ((aInst_closed E.hyp (aInst_compose hcway hA)).2.1 π
          (List.mem_append_right _ hmem))
      refine ⟨_, Or.inr ⟨mm.label, k, rfl⟩, hsp, ?_⟩
      by_cases hF0 : F = []
      · rw [hF0]
        exact Or.inl List.nil_prefix
      · obtain ⟨dd, hcl⟩ := hcls1 hF0
        have h0 : oI (Below F F) I := by
          have := (region_inst (aInst_region E hcway hsc).1).2.2 F.length (hRt hF0)
          rwa [hIt] at this
        exact oP_path ((aRel_ren (E.wlaws hcl) h0 rfl hA).2.1 π hmem)
  obtain ⟨hcan, hInn, htake⟩ := canon_step_read hT1 hFi hFc hcls hRF hx hsp hb hd
  refine ⟨hcan, hInn, htake, fun n hn => ?_⟩
  obtain ⟨hn', hte⟩ := rootAt_of_step hx hsp.1 hsp.2 hn
  rw [hte]
  exact hRF n hn'

/-! ## The places of a finished walk -/

section Walk

variable {nodes : List ir.program.Node} {leads : List Bool}
  {units : List (Usize × Usize × Usize)} {T : List Key} {heap : eval.heap.Heap} {ps : List Place}
  {insts : List Usize} {gedges : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
  {own : alloc.vec.Vec eval.query.table.IdSet}
  {Ls : List (List (Usize × Usize × eval.query.table.IdSet))}

/-- **The places of a finished walk**: every id of an own set or of a step is a place of the table
whose roots are first under `T` and whose innermost root the edges spell (`PlacesWf`). -/
theorem placesWf_walk (E : Env w A L)
    (hEs : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      gedges Es)
    (hins : ∀ x ∈ insts, ∃ J, InstanceRep nodes heap x.val J ∧ WalkInst w J ∧
      RootsFirst w T J.path)
    (hspl : ∀ x ∈ insts, ∃ J F C, InstanceRep nodes heap x.val J ∧ Innermost J.path F.length ∧
      F <+: J.path ∧ SpellsH heap gedges F C)
    (hLs : Ls.length = own.val.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)
    {P : List Nat}
    (hP : ∀ x ∈ P, (∃ (j : Nat) (s : eval.query.table.IdSet) (ys : List Nat),
      own.val[j]? = some s ∧ IdSetRep s ys ∧ x ∈ ys) ∨
      ∃ st ∈ Ls.flatten, ∃ ys, IdSetRep st.2.2 ys ∧ x ∈ ys) :
    PlacesWf w ps T P Es := by
  -- what the walk recorded at an index, with the innermost root of its instance spelled
  have hat : ∀ (u : Usize) mine news, own.val[u.val]? = some mine → Ls[u.val]? = some news →
      ∃ ci I D W1 heap1 ps1 chs F C, insts[u.val]? = some ci ∧ InstanceRep nodes heap ci.val I ∧
        WalkInst w I ∧ HeapExtends heap1 heap ∧ ps1 <+: ps ∧ ReadsOk ps1 mine ∧
        (∀ ρ, Holds ps1 mine ρ ↔ OwnAt w leads units D I ρ) ∧
        GCOk nodes w leads D I W1 heap1 ps1 chs ∧
        (∃ T1, T1 <+: T ∧ CanonFacts w W1 ps1 T1) ∧
        (∀ (c : Nat) st, news[c]? = some st → ∃ ch, chs[c]? = some ch ∧
          StepOut nodes w T I.path heap W1 insts gedges u ch st) ∧
        RootsFirst w T I.path ∧ Innermost I.path F.length ∧ F <+: I.path ∧ Spells Es F C := by
    intro u mine news hm hn
    obtain ⟨ci, I, D, W1, heap1, ps1, chs, h1, h2, h3, -, h5, h6, h7, h8, h9, ⟨T1, hT1, hcf, -⟩,
      -, h11⟩ := hwk u mine news hm hn
    have hci : ci ∈ insts := List.mem_of_getElem? h1
    obtain ⟨J, hJ, -, hRF⟩ := hins ci hci
    obtain ⟨J', F, C, hJ', hFi, hFc, hsp⟩ := hspl ci hci
    have e1 : J = I := Lists.instanceFun hJ I h2
    have e2 : J' = I := Lists.instanceFun hJ' I h2
    rw [e1] at hRF
    rw [e2] at hFi hFc
    exact ⟨ci, I, D, W1, heap1, ps1, chs, F, C, h1, h2, h3, h5, h6, h7, h8, h9, ⟨T1, hT1, hcf⟩,
      h11, hRF, hFi, hFc, spells_of_spellsH hEs hsp⟩
  intro x hx
  rcases hP x hx with ⟨j, s, ys, hj, hys, hxy⟩ | ⟨st, hst, ys, hys, hxy⟩
  · -- an own place: at its instance
    have hjl : j < own.val.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨u, rfl⟩ := exists_index own hjl
    obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ci, I, D, W1, heap1, ps1, chs, F, C, -, -, -, -, hps1, ⟨xs, hxs, hxl⟩, hown, -, -, -,
      hRF, hFi, hFc, hsp⟩ := hat u s news hj hnews
    have hxs' : x ∈ xs := by rw [idSetRep_same hxs hys]; exact hxy
    obtain ⟨π, hπ⟩ : ∃ π, ps1[x]? = some π := ⟨_, List.getElem?_eq_getElem (hxl x hxs')⟩
    have hO : OwnAt w leads units D I π :=
      (hown π).mp ⟨x, by rw [idsOf_eq hxs]; exact hxs', hπ⟩
    have hpath : Place.path π = I.path := by
      rcases hO with ⟨sd, -, xu, -, -, rfl⟩ | ⟨mm, -, m, -, -, rfl⟩ <;> rfl
    refine ⟨π, F.length, C, getElem?_of_prefix hps1 hπ, hpath ▸ hRF, hpath ▸ hFi, ?_⟩
    rw [hpath, ← (List.prefix_iff_eq_take.mp hFc)]
    exact hsp
  · -- a place a step reads: its own canonical place, at the innermost root of its instance
    obtain ⟨jj, c, news, hj, hc⟩ := mem_flatten_idx hst
    have hjl : jj < own.val.length := hLs ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨u, rfl⟩ := exists_index own hjl
    obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine :=
      ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨ci, I, D, W1, heap1, ps1, chs, F, C, -, -, hWI, -, hps1, -, -,
      ⟨-, -, hgch, -, -, -⟩, ⟨T1, hT1, hcf⟩, h11, hRF, hFi, hFc, hsp⟩ := hat u mine news hmine hj
    obtain ⟨ch, hch, hso⟩ := h11 c st hc
    obtain ⟨-, I', xs, -, hxs, -, ys', hys', hyi⟩ := hso
    have hx' : x ∈ ys' := by rw [idSetRep_same hys' hys]; exact hxy
    obtain ⟨x0, hx0, j0, hj0, rfl⟩ := (hyi _).mp hx'
    obtain ⟨π, ks, hπ, -, hcan, hdone⟩ := hcf.1 x0 j0 hj0
    have hH : Holds ps1 ch.reads π := ⟨x0, by rw [idsOf_eq hxs]; exact hx0, hπ⟩
    obtain ⟨e1, hInn, htake, hRFπ⟩ := gchild_read_canon E hWI hT1 hRF hFi hFc
      (hgch ch (List.mem_of_getElem? hch)) hH hdone
    rw [e1] at hcan
    refine ⟨π, F.length, C, getElem?_of_prefix hps1 hcan, hRFπ, hInn, ?_⟩
    rw [htake]
    exact hsp

end Walk

/-! ## What the closure of the machine reads of the places of a `Globals` -/

/-- **A decided id of a place of a `Globals` is its own canonical id** (`canon[x] = Some(x)` once
decided): its roots are first, so `canonicalize` swaps none (`loop_fixed`), and the table has no
two equal places. An id that is not decided yet stays undecided (`World::id` pushes `None`). -/
theorem placesWf_canon {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {P : List Nat} {Es : List (Key × Key × Key)}
    (hP : PlacesWf w ps T P Es) {x : Nat} (hx : x ∈ P) {j : Usize}
    (hj : W.canon.val[x]? = some (some j)) : j.val = x := by
  obtain ⟨π0, -, -, hπ0, hRF, -, -⟩ := hP x hx
  obtain ⟨π, π', -, -, h1, h2, -, -, -, -, -, ⟨s, hl, -⟩⟩ := h.canon x j hj
  rw [hπ0] at h1
  cases h1
  have he : π' = π0 := loop_fixed hl fun n hn _ => firstMet_find (hRF n hn)
  subst he
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h2).1 h.table.2.1).mp
    (h2.trans hπ0.symm)

/-- **The innermost root of a place of a `Globals` is fixed by the roots met** (`FixedIn`, what the
nodes of the machine ask of their roots). -/
theorem placesWf_fixed {ps : List Place} {T : List Key} {P : List Nat}
    {Es : List (Key × Key × Key)} (hP : PlacesWf w ps T P Es) {x : Nat} (hx : x ∈ P) :
    ∃ (π : Place) (n : Nat) (C : Key), ps[x]? = some π ∧ Innermost (Place.path π) n ∧
      FixedIn w T n ((Place.path π).take n) ∧ Spells Es ((Place.path π).take n) C := by
  obtain ⟨π, n, C, h1, hRF, hInn, hsp⟩ := hP x hx
  refine ⟨π, n, C, h1, hInn, fun n' hn' hle => ?_, hsp⟩
  have hnl : n ≤ (Place.path π).length := by
    rcases hInn with ⟨rfl, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr.le_length
  have ht : ((Place.path π).take n).take n' = (Place.path π).take n' := by
    rw [List.take_take, min_eq_left hle]
  have hr : RootAt (Place.path π) n' := by
    have e : Place.path π = (Place.path π).take n ++ (Place.path π).drop n :=
      (List.take_append_drop n _).symm
    rw [e]
    exact (rootAt_append (by simp; omega)).mpr hn'
  rw [ht]
  exact hRF n' hr

end Lemma.Link.QueryWorld
