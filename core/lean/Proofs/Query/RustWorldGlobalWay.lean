module
public import Proofs.Query.RustWorldGlobalComplete
public import Proofs.Query.RustWorldGlobalLeadBack
public import Proofs.SiteInv

/-! Part C9d of goal 5: the pieces of the completeness of a finished global walk along a way of the
model. A way of one part from an instance is an application or a row (`aRel_app_one`,
`aRel_row_one`); the innermost root of a key is unique (`innermost_unique`); a walked instance has
one index (`idx_unique`); a key on the way to a named unit is sited (`sited_of_toUnit`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Ways of one part -/

/-- A way from an instance to its own key is empty. -/
theorem aRel_self {p0 : Key} {i0 i : Instance} {rs : List Place} {K : Key}
    (h : ARel w p0 i0 K i rs) (hK : K = p0) : i = i0 ∧ rs = [] := by
  cases h with
  | base => exact ⟨rfl, rfl⟩
  | app hi _ _ _ =>
    have := (aRel_prefix hi).length_le
    rw [← hK] at this
    simp at this
  | row hi _ _ _ _ _ _ =>
    have := (aRel_prefix hi).length_le
    rw [← hK] at this
    simp at this

/-- **A way of one application from an instance.** -/
theorem aRel_app_one {c J : Instance} {n : Nat} {rs : List Place} {K : Key}
    (h : ARel w c.path c K J rs) (hK : K = c.path ++ [.application n]) :
    ∃ l e, w.ctx.evidence.application c.definition n = some (l, e) ∧
      MayOut w ⟨c.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = K ∧ rs = [⟨c.frameOf l, e⟩] := by
  cases h with
  | base => simp at hK
  | @app p i j n' l e rs0 hi he hm hp =>
    obtain ⟨rfl, hn⟩ := List.append_inj' hK rfl
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn
    subst hn
    obtain ⟨rfl, rfl⟩ := aRel_self hi rfl
    exact ⟨l, e, he, hm, hp, by simp⟩
  | row _ _ _ _ _ _ _ =>
    have := congrArg List.getLast? hK
    simp at this

/-- **A way of one row from an instance.** -/
theorem aRel_row_one {c J : Instance} {l k : Nat} {rs : List Place} {K : Key}
    (h : ARel w c.path c K J rs) (hK : K = c.path ++ [.label l, .position k]) :
    ∃ D m t, w.ctx.prog.definitions[c.definition]? = some D ∧ D.member l = some m ∧
      w.RowsRead c l m ∧ ElemFrom w ⟨c.frame l, m.expr⟩ t ∧ ForceOut w t (.val (.inst J)) ∧
      J.path = K ∧ rs = [⟨c.frame l, m.expr⟩] ++ t.reads := by
  cases h with
  | base => simp at hK
  | app _ _ _ _ =>
    have := congrArg List.getLast? hK
    simp at this
  | @row p i r l' k' D m t rs0 hi hD hmm hr ht hf hp =>
    obtain ⟨rfl, hn⟩ := List.append_inj' hK rfl
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hn
    obtain ⟨rfl, rfl⟩ := hn
    obtain ⟨rfl, rfl⟩ := aRel_self hi rfl
    exact ⟨D, m, t, hD, hmm, hr, ht, hf, hp, by simp⟩

/-! ## Roots and indices -/

/-- **A walked instance has one index**: the instances are distinct cells, one per instance. -/
theorem idx_unique {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {insts : List Usize} (hnd : insts.Nodup) {a b : Nat} {x y : Usize}
    (ha : insts[a]? = some x) (hb : insts[b]? = some y) {I : Instance}
    (hx : InstanceRep nodes heap x.val I) (hy : InstanceRep nodes heap y.val I) : a = b := by
  have hxy : x = y := UScalar.eq_of_val_eq (hw.2.2.2.2.2.1 _ _ _ hx hy)
  subst hxy
  have hal := (List.getElem?_eq_some_iff.mp ha).1
  have hbl := (List.getElem?_eq_some_iff.mp hb).1
  have e1 := (List.getElem?_eq_some_iff.mp ha).2
  have e2 := (List.getElem?_eq_some_iff.mp hb).2
  have := (List.Nodup.getElem_inj_iff hnd (hi := hal) (hj := hbl)).mp (e1.trans e2.symm)
  exact this

/-- **A key on the way to a unit that a value of the shape of a member names is sited**, when it
does not end in a label. -/
theorem sited_of_toUnit {d l : Nat} {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu)
    {κ : Key} (ht : ToUnit fu.1 κ) (hκ : ∀ κ0 l', κ ≠ κ0 ++ [.label l']) :
    ∃ q f, Key.Matches κ q ∧ w.ctx.evidence.site q = some f := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨-, dd0, hs0, -⟩ := named_units hn
  obtain ⟨q', hq', hmq'⟩ := ht
  have hnl : ∀ q0 l', q' ≠ q0 ++ [.label l'] := by
    rintro q0 l' rfl
    obtain ⟨κ0, rfl⟩ := matches_label_end hmq'
    exact hκ κ0 l' rfl
  obtain ⟨f', hs', -⟩ := site_back (U := fun _ => True) ((hsr _ _).mp hs0) hq' hnl
  exact ⟨q', f', hmq', (hsr _ _).mpr hs'⟩

/-! ## The steps of a way that the walk takes -/

/-- **A member of a definition is a member at an index, the first of its label.** -/
theorem member_idx {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    ∃ mi, mi < D.members.length ∧ D.members[mi]? = some m ∧ m.label = l ∧
      D.members.findIdx? (fun y => decide (y.label = m.label)) = some mi := by
  unfold Definition.member at h
  obtain ⟨hl, mi, hmi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hml : m.label = l := by simpa using hl
  refine ⟨mi, hmi, by rw [List.getElem?_eq_getElem hmi, hget], hml, ?_⟩
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hmi, by rw [hget]; simp, fun j hj => ?_⟩
  have := hbefore j hj
  rw [hml]
  simpa using this

/-- **A step of one application of a canonical instance toward a definition that leads to a unit
is a step that the walk takes**, for each place it reads. -/
theorem walkStep_app {leads : List Bool} {D : Definition} {c J : Instance} {n : Nat}
    {rs : List Place} (h : ARel w c.path c (c.path ++ [.application n]) J rs)
    (hlead : leads[J.definition]? = some true) : ∀ ρ ∈ rs, WalkStep w leads D c J ρ := by
  obtain ⟨l, e, he, hm, hp, rfl⟩ := aRel_app_one h rfl
  intro ρ hρ
  simp only [List.mem_singleton] at hρ
  subst hρ
  obtain ⟨f, args, rfl⟩ := evidence_apply he
  have hJ := mayOut_apply hm
  have hf : J.definition = f := by rw [hJ]; rfl
  refine Or.inl ⟨n, ⟨l, f, args, he, hf ▸ hlead⟩, ⟨l, _, he, hm, hp⟩, ⟨l, _, he, rfl⟩⟩

/-- **A step of one row of a canonical instance at a site, of a `given` list of rows whose
definition leads to a unit, is a step that the walk takes**, for each place it reads. -/
theorem walkStep_row {leads : List Bool} {D : Definition} {c J : Instance} {l k : Nat}
    {rs : List Place} (h : ARel w c.path c (c.path ++ [.label l, .position k]) J rs)
    (hD : w.ctx.prog.definitions[c.definition]? = some D)
    (hsite : (w.ctx.evidence.site (Demand.zeroToOne c.path)).isSome = true)
    (hrl : ∀ m, D.member l = some m → RowLead leads m) :
    ∀ ρ ∈ rs, WalkStep w leads D c J ρ := by
  obtain ⟨D', m, t, hD', hm, hr, ht, hf, hp, rfl⟩ := aRel_row_one h rfl
  rw [hD] at hD'
  cases hD'
  obtain ⟨mi, hmi, hget, hml, hfi⟩ := member_idx hm
  intro ρ hρ
  refine Or.inr ⟨m, ⟨mi, hmi, hget, hsite, hrl m hm, hfi⟩, D, m, t, hD, hml ▸ hm, hml ▸ hr,
    hml ▸ ht, hf, ⟨k, by rw [hp, hml]; simp, fun y hy => by cases hy⟩, ?_⟩
  rcases List.mem_append.mp hρ with hρ | hρ
  · simp only [List.mem_singleton] at hρ
    subst hρ
    exact Or.inr (Or.inl (by rw [hml]))
  · exact Or.inr (Or.inr hρ)

/-! ## The leads at a key on the way to a unit -/

section Leads

variable (E : Env w A L) {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    (hlen : leads.length = w.ctx.prog.definitions.length)

include E hok hall hu hleads hlen in
/-- **The definition of an instance on the way to a named unit leads to a unit**, when its key does
not end in a label. -/
theorem lead_inst {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu) {κ : Key} {i : Instance}
    {rs : List Place} (hi : AInstanceAt w κ i rs) (ht : ToUnit fu.1 κ)
    (hκ : ∀ κ0 l', κ ≠ κ0 ++ [.label l']) : leads[i.definition]? = some true := by
  obtain ⟨q, f, hm, hs⟩ := sited_of_toUnit hn ht hκ
  have hL := lead_of_named E hok hall hu hleads hlen hκ hm hs hn ht
  have hMS := (region_inst (aInst_region E hi ⟨q, f, hm, hs⟩).1).1
  have hp := aInst_path hi
  have hf : f = i.definition := hMS q (by rw [hp]; exact hm) f hs
  rw [← hf]
  exact hL

include E hok hall hu hleads hlen in
/-- **The rows of a list of an instance on the way to a named unit through a row of it lead to a
unit**: the list is a `given` list of rows whose definition leads to a unit. -/
theorem rowLead_inst {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu) {κ : Key}
    {i r : Instance} {rs : List Place} (hi : AInstanceAt w κ i rs) {l' k : Nat}
    {D : Definition} {m : MemberDecl} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l' = some m) (hr : w.RowsRead i l' m) {rs' : List Place}
    (hi' : AInstanceAt w (κ ++ [.label l', .position k]) r rs')
    (ht : ToUnit fu.1 (κ ++ [.label l', .position k])) : RowLead leads m := by
  have hκ : ∀ κ0 l'', κ ++ [.label l', .position k] ≠ κ0 ++ [.label l''] := by
    intro κ0 l'' h
    have := congrArg List.getLast? h
    simp at this
  have hL := lead_inst E hok hall hu hleads hlen hn hi' ht hκ
  obtain ⟨q, f, hmq, hs⟩ := sited_of_toUnit hn ht hκ
  obtain ⟨q0, b, rfl, hm0, hmb⟩ := matches_append hmq
  obtain ⟨j, rfl⟩ : ∃ j, b = [.label l', .position j] := by
    cases hmb with
    | cons h1 hb2 =>
      cases hb2 with
      | cons h2 hb3 =>
        cases hb3
        simp only [Segment.Matches] at h1
        subst h1
        rcases k with _ | k
        · obtain ⟨j, rfl, -⟩ := h2
          exact ⟨j, rfl⟩
        · simp only [Segment.Matches] at h2
          subst h2
          exact ⟨k + 1, rfl⟩
  obtain ⟨d0, D0, m0, hs0, hD0, hm0', hty⟩ :=
    FramesSitedProof.site_row_inv (Ctx.sitesRight w.ctx) hs
  have hMS := (region_inst (aInst_region E hi ⟨q0, d0, hm0, hs0⟩).1).1
  have hd0 : d0 = i.definition := hMS q0 (by rw [aInst_path hi]; exact hm0) d0 hs0
  subst hd0
  rw [hD] at hD0
  cases hD0
  rw [hm] at hm0'
  cases hm0'
  have hMSr := (region_inst (aInst_region E hi' ⟨_, f, hmq, hs⟩).1).1
  have hfr : f = r.definition := hMSr _ (by rw [aInst_path hi']; exact hmq) f hs
  obtain ⟨fb, hfb, -⟩ := rowsRead_given E.hyp hi hD hm hr
  refine ⟨f, hty, hfr ▸ hL, ?_⟩
  rw [hfb]
  trivial

end Leads

/-! ## What the walk stands for at an instance of the model -/

/-- **What a finished walk stands for at an instance `i` of the model**: the walked index `j` of a
canonical instance `c` with its roots first, its innermost root `F` (the empty key when it has
none), a root `C` that the edges `Es` spell for `F`; `i` is `c` (no root), or `c` with `F` swapped
for `C`, a root of its class, and `i` holds only keys below the two roots. -/
def Stands (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (insts : List Usize)
    (T : List Key) (Es : List (Key × Key × Key)) (j : Nat) (i : Instance) : Prop :=
  ∃ ci c F C, insts[j]? = some ci ∧ InstanceRep nodes heap ci.val c ∧ Innermost c.path F.length ∧
    F <+: c.path ∧ RootsFirst w T c.path ∧ Spells Es F C ∧
    ((F = [] ∧ C = [] ∧ i = c) ∨
      ((∃ dd, OneClass w C F dd) ∧ i = rI (swapK F C) c ∧ oI (Below F C) i))

/-- **The canonical child of a step of a canonical instance stands for the child of the model**:
the child itself, at the innermost root of its parent (`cb ≤ pb`), or the row at the first root of
the class of the root the child is, whose edge spells the root of the child of the model
(`pb < cb`). -/
theorem stands_child {nodes : List ir.program.Node} (E : Env w A L) {T : List Key}
    (hGM : GoodMet w T) {heap : eval.heap.Heap} {insts : List Usize}
    {gedges : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
    (hEs : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      gedges Es)
    (hins : ∀ x ∈ insts, ∃ J, InstanceRep nodes heap x.val J ∧ WalkInst w J ∧
      RootsFirst w T J.path)
    {c : Instance} {F C : Key} (hFi : Innermost c.path F.length) (hFc : F <+: c.path)
    (hsp : Spells Es F C)
    {x : Key} (hx : (∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k])
    {J i' : Instance} (hJp : J.path = c.path ++ x) {rsJ : List Place}
    (hai : AInstanceAt w J.path J rsJ) (hsJ : Sited w J.path)
    (hrel : (F = [] ∧ C = [] ∧ i' = J) ∨
      ((∃ dd, OneClass w C F dd) ∧ i' = rI (swapK F C) J ∧ oI (Below F C) i'))
    {T0 : List Key} (hT0 : T0 <+: T) {ci' : Usize} {e : Option (Usize × Usize × Usize)}
    (hco : ChildOut nodes w T0 c.path J heap (ci', e)) (hed : ∀ y, e = some y → y ∈ gedges)
    {xi : Nat} (hci : insts[xi]? = some ci') : Stands nodes w heap insts T Es xi i' := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := hco
  have hpb : pb = F.length := innermost_unique hp hFi
  subst hpb
  have hstep : (∃ n, J.path = c.path ++ [.application n]) ∨
      ∃ l j, J.path = c.path ++ [.label l, .position j] := by
    rcases hx with ⟨n, rfl⟩ | ⟨l, k, rfl⟩
    · exact Or.inl ⟨n, hJp⟩
    · exact Or.inr ⟨l, k, hJp⟩
  obtain ⟨c', hc'r, -, hRF'⟩ := hins ci' (List.mem_of_getElem? hci)
  have hFJ : F <+: J.path := by rw [hJp]; exact hFc.trans (List.prefix_append _ _)
  by_cases hle : cb ≤ F.length
  · have hc'J : c' = J := Lists.instanceFun hc'r J (h1 hle).2
    subst hc'J
    have hcb : cb = F.length := by
      refine le_antisymm hle ?_
      rcases hFi with ⟨h0, -⟩ | ⟨hr, -⟩
      · omega
      · have hr' : RootAt c'.path F.length := by
          rw [hJp]
          exact (rootAt_append (by
            have := hFc.length_le
            omega)).mpr hr
        exact innermost_max hc hr'
    subst hcb
    exact ⟨ci', c', F, C, hci, hc'r, hc, hFJ, hRF', hsp, hrel⟩
  · have hlt : F.length < cb := by omega
    obtain ⟨hInT, hrep, a, b, c3, hx3, ha, hb, hc3⟩ := h2 hlt
    obtain ⟨hrR, hcbl, -⟩ := child_root hstep hp hc hlt
    have hRI : J.path.take cb = J.path := by rw [hcbl, List.take_length]
    obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsJ hrR
    rw [hRI] at hIsR hInT hrep hc3
    have hJ : J = .mk dd J.path [] := root_inst E.hyp hIsR E.openKey hai
    set F'' := firstMet w T0 J.path with hF''
    have hOne : OneClass w J.path F'' dd := by
      have h := (firstMet_choice E (goodMet_roots hGM)).rep _ dd hIsR
      rwa [firstMet_pre hT0 hInT] at h
    have hc'v : c' = .mk dd F'' [] := by
      refine Lists.instanceFun hc'r _ ?_
      by_cases hfx : F'' = J.path
      · simp only [hfx, ↓reduceIte] at hrep
        rw [hfx]
        rwa [← hJ]
      · simp only [hfx, ↓reduceIte] at hrep
        have e1 : rI (swapK J.path F'') J = .mk dd F'' [] := by
          have h0 : ∀ p, J = .mk dd p [] → rI (swapK p F'') J = .mk dd F'' [] := by
            rintro p hp'
            rw [hp']
            simp only [rI, rArgs, Instance.mk.injEq, true_and, and_true]
            exact swap_root
          exact h0 _ hJ
        rwa [e1] at hrep
    subst hc'v
    -- the edge
    obtain ⟨k3, hk3, hk1, hk2, hk3'⟩ := forall₂_mem_left hEs (hed _ hx3)
    have e1 := pathRep_fun ha hk1
    have e2 := pathRep_fun hb hk2
    have e3 := pathRep_fun hc3 hk3'
    set rel := (J.path.drop F.length).take (cb - F.length) with hrel'
    have hJF : J.path = F ++ rel := by
      rw [hrel', hcbl]
      have : (J.path.drop F.length).take (J.path.length - F.length) = J.path.drop F.length := by
        rw [List.take_of_length_le (by simp)]
      rw [this]
      conv_lhs => rw [← List.take_append_drop F.length J.path]
      rw [(List.prefix_iff_eq_take.mp hFJ).symm]
    have hJt : J.path.take F.length = F := (List.prefix_iff_eq_take.mp hFJ).symm
    have hmem : (F, rel, F'') ∈ Es := by
      have : k3 = (F, rel, F'') := by
        obtain ⟨k31, k32, k33⟩ := k3
        simp only at e1 e2 e3
        rw [← e1, ← e2, ← e3, hJt]
      rw [← this]
      exact hk3
    have hsp' : Spells Es F'' (C ++ rel) := Spells.edge hsp hmem
    have hR2 : IsRoot w F'' dd := hOne.root2
    have hi' : i' = .mk dd (C ++ rel) [] := by
      rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, -⟩
      · rw [hJ, hJF]
      · rw [hJ]
        simp only [rI, rArgs, Instance.mk.injEq, true_and, and_true]
        rw [hJF, swap_below]
    have hOne' : OneClass w (C ++ rel) F'' dd := by
      rcases hrel with ⟨rfl, rfl, -⟩ | ⟨⟨dd', hcl⟩, -, -⟩
      · simpa [hJF] using hOne
      · have hIsR' : IsRoot w (F ++ rel) dd := hJF ▸ hIsR
        exact oneClass_trans E (oneClass_shift E hcl hIsR') (hJF ▸ hOne)
    refine ⟨ci', _, F'', C ++ rel, hci, hc'r, innermost_root hR2, List.prefix_refl _, hRF', hsp',
      Or.inr ⟨⟨dd, hOne'⟩, ?_, ?_⟩⟩
    · rw [hi']
      simp only [rI, rArgs, Instance.mk.injEq, true_and, and_true]
      exact swap_root.symm
    · rw [hi']
      exact (oI_mk _ _ _ _).2 ⟨Or.inr (List.prefix_refl _), by simp⟩

/-- The canonical child of a child is one instance, whatever the roots met that `T` extends. -/
theorem childOut_same {nodes : List ir.program.Node} {T T0 T0' : List Key} (hT0 : T0 <+: T)
    (hT0' : T0' <+: T) {Kp : Key} {J : Instance} {heap : eval.heap.Heap} {ci ci' : Usize}
    {e e' : Option (Usize × Usize × Usize)} (h : ChildOut nodes w T0 Kp J heap (ci, e))
    (h' : ChildOut nodes w T0' Kp J heap (ci', e')) :
    ∃ c, InstanceRep nodes heap ci.val c ∧ InstanceRep nodes heap ci'.val c := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := h
  obtain ⟨pb', cb', hp', hc', h1', h2'⟩ := h'
  have e1 := innermost_unique hp hp'
  have e2 := innermost_unique hc hc'
  subst e1 e2
  by_cases hle : cb ≤ pb
  · exact ⟨J, (h1 hle).2, (h1' hle).2⟩
  · have hlt : pb < cb := by omega
    obtain ⟨hin, hr, -⟩ := h2 hlt
    obtain ⟨hin', hr', -⟩ := h2' hlt
    have hf : firstMet w T0 (J.path.take cb) = firstMet w T0' (J.path.take cb) := by
      rw [← firstMet_pre hT0 hin, ← firstMet_pre hT0' hin']
    rw [hf] at hr
    exact ⟨_, hr, hr'⟩

/-- The swap of the empty key with itself changes no place. -/
theorem rP_swap_nil (π : Place) : rP (swapK [] []) π = π := by
  have hid : swapK ([] : Key) [] = fun k => k := by
    funext k
    rw [swap_one (List.nil_prefix)]
    simp
  rw [hid, Closure.rP_id]

/-- What the id `y` of `ps` stands for with the edges `Es`: the place at `y`, at its innermost root
`F`, swapped for a root `C` that `Es` spell for `F` (`GlobalsHold` at one id). -/
def HoldAt (ps : List Place) (Es : List (Key × Key × Key)) (y : Nat) (ρ : Place) : Prop :=
  ∃ π F C, ps[y]? = some π ∧ Innermost (Place.path π) F.length ∧
    (Place.path π).take F.length = F ∧ Spells Es F C ∧ ρ = rP (swapK F C) π

theorem globalsHold_of_holdAt {ps : List Place} {P : List Nat} {Es : List (Key × Key × Key)}
    {y : Nat} (hy : y ∈ P) {ρ : Place} (h : HoldAt ps Es y ρ) : GlobalsHold ps P Es ρ := by
  obtain ⟨π, F, C, h1, h2, h3, h4, h5⟩ := h
  exact globalsHold_of hy h1 h2 h3 h4 h5

section Step

variable {nodes : List ir.program.Node} (E : Env w A L) {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    (hlen : leads.length = w.ctx.prog.definitions.length)
    {T : List Key} (hGM : GoodMet w T) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {ps : List Place} {insts : List Usize} (hnd : insts.Nodup)
    {gedges : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
    (hEs : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      gedges Es)
    (hins : ∀ x ∈ insts, ∃ J, InstanceRep nodes heap x.val J ∧ WalkInst w J ∧
      RootsFirst w T J.path)
    {own : alloc.vec.Vec eval.query.table.IdSet}
    {Ls : List (List (Usize × Usize × eval.query.table.IdSet))}
    (hLs : Ls.length = own.val.length) (hol : own.val.length = insts.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)

include E hok hall hu hleads hlen hGM hw hnd hEs hins hLs hol hwk in
/-- **A step of the model from an instance the walk stands for, toward a named unit, is a step of
the walk**: from the index of the instance to an index that stands for the child, and every place
the step reads is what an id of a step from the index to that index stands for (`HoldAt`). -/
theorem stands_step {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu) {j : Nat}
    {i : Instance} (hst : Stands nodes w heap insts T Es j i) {rs0 : List Place}
    (hi : AInstanceAt w i.path i rs0) {x : Key}
    (hx : (∃ n, x = [.application n]) ∨ ∃ l k, x = [.label l, .position k]) {i' : Instance}
    {rsA : List Place} (hA : ARel w i.path i (i.path ++ x) i' rsA)
    (ht : ToUnit fu.1 (i.path ++ x)) :
    ∃ st ∈ Ls.flatten, st.1.val = j ∧ Stands nodes w heap insts T Es st.2.1.val i' ∧
      ∀ ρ ∈ rsA, ∃ st' ∈ Ls.flatten, st'.1.val = j ∧ st'.2.1.val = st.2.1.val ∧
        ∃ ys, IdSetRep st'.2.2 ys ∧ ∃ y ∈ ys, HoldAt ps Es y ρ := by
  obtain ⟨ci, c, F, C, hci, hcr, hFi, hFc, hRF, hsp, hrel⟩ := hst
  have hjl : j < own.val.length := hol ▸ (List.getElem?_eq_some_iff.mp hci).1
  obtain ⟨u, rfl⟩ := exists_index own hjl
  obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine := ⟨_, List.getElem?_eq_getElem hjl⟩
  obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ci0, I, D, hci0, hIr, hWI, hD, hstep⟩ := walked_complete (hwk u mine news hmine hnews)
  rw [hci] at hci0
  cases hci0
  have hIc : c = I := (Lists.instanceFun hIr c hcr).symm
  subst hIc
  have hi'p : i'.path = i.path ++ x := ARel.path_eq rfl hA
  have hai' : AInstanceAt w (i.path ++ x) i' (rs0 ++ rsA) := aInst_compose hi hA
  have hκ : ∀ κ0 l', i.path ++ x ≠ κ0 ++ [.label l'] := by
    intro κ0 l' h
    have := congrArg List.getLast? h
    rcases hx with ⟨n, rfl⟩ | ⟨l, k, rfl⟩ <;> simp at this
  obtain ⟨q', f', hmq', hsq'⟩ := sited_of_toUnit hn ht hκ
  have hsi' : Sited w i'.path := ⟨q', f', by rw [hi'p]; exact hmq', hsq'⟩
  -- the step of the canonical instance
  obtain ⟨J, rsc, hA', hJdef, hJrel, hrd⟩ : ∃ J rsc, ARel w c.path c (c.path ++ x) J rsc ∧
      J.definition = i'.definition ∧
      ((F = [] ∧ C = [] ∧ i' = J) ∨
        ((∃ dd, OneClass w C F dd) ∧ i' = rI (swapK F C) J ∧ oI (Below F C) i')) ∧
      ∀ ρ ∈ rsA, ∃ ρc ∈ rsc, ρ = rP (swapK F C) ρc ∧ Below F C (Place.path ρc) := by
    rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨⟨dd, hcl⟩, rfl, hoi⟩
    · refine ⟨i', rsA, hA, rfl, Or.inl ⟨rfl, rfl, rfl⟩, fun ρ hρ => ⟨ρ, hρ, (rP_swap_nil ρ).symm,
        Or.inl List.nil_prefix⟩⟩
    · have hW := E.wlaws hcl.symm
      obtain ⟨hi'K, hrsK, hA'⟩ := aRel_ren hW hoi rfl hA
      have hK : Below F C (rI (swapK F C) c).path := oI_path _ hoi
      rw [rI_rI hW.laws.inv, hW.laws.app _ x hK, rI_path, hW.laws.inv] at hA'
      refine ⟨rI (swapK F C) i', _, hA', by simp, Or.inr ⟨⟨dd, hcl⟩, (rI_rI hW.laws.inv _).symm,
        hi'K⟩, fun ρ hρ => ⟨rP (swapK F C) ρ, List.mem_map_of_mem hρ,
        (rP_rP hW.laws.inv ρ).symm, oP_path (oP_rP hW.laws.keep (hrsK ρ hρ))⟩⟩
  have hJp : J.path = c.path ++ x := ARel.path_eq rfl hA'
  obtain ⟨⟨rsC, hcway⟩, hsc⟩ := hWI
  have hidef : i.definition = c.definition := by
    rcases hrel with ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩ <;> simp
  have haiJ : AInstanceAt w J.path J (rsC ++ rsc) := hJp ▸ aInst_compose hcway hA'
  have hsJ : Sited w J.path := by
    rcases hJrel with ⟨rfl, rfl, rfl⟩ | ⟨⟨dd, hcl⟩, rfl, -⟩
    · exact hsi'
    · obtain ⟨z, hz⟩ := hFc
      have h1 : J.path = F ++ (z ++ x) := by rw [hJp, ← hz, List.append_assoc]
      have h2 : (rI (swapK F C) J).path = C ++ (z ++ x) := by rw [rI_path, h1, swap_below]
      rw [h2] at hsi'
      rw [h1]
      exact sited_shift E hcl.symm hsi'
  -- every place the canonical step reads is one the walk takes
  have hws : ∀ ρc ∈ rsc, WalkStep w leads D c J ρc := by
    rcases hx with ⟨n, rfl⟩ | ⟨l', k, rfl⟩
    · refine walkStep_app hA' ?_
      rw [hJdef]
      exact lead_inst E hok hall hu hleads hlen hn hai' ht hκ
    · have hsite : (w.ctx.evidence.site (Demand.zeroToOne c.path)).isSome = true := by
        obtain ⟨dd, hdd⟩ := sited_iff.mp hsc
        rw [hdd]
        rfl
      refine walkStep_row hA' hD hsite fun m hm => ?_
      obtain ⟨D0, m0, t0, hD0, hm0, hr0, -, -, -, -⟩ := aRel_row_one hA rfl
      rw [hidef, hD] at hD0
      cases hD0
      rw [hm] at hm0
      cases hm0
      exact rowLead_inst E hok hall hu hleads hlen hn hi (by rw [hidef]; exact hD) hm hr0 hai' ht
  -- the first place the canonical step reads gives the step
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0, ρ0 ∈ rsc := by
    rcases hx with ⟨n, rfl⟩ | ⟨l', k, rfl⟩
    · obtain ⟨-, -, -, -, -, rfl⟩ := aRel_app_one hA' rfl
      exact ⟨_, List.mem_singleton_self _⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := aRel_row_one hA' rfl
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
  obtain ⟨c0, st0, hst0, hst01, ⟨T0, ci', e, hT0, hco, hci', hed⟩, -⟩ :=
    hstep J ρ0 (hws ρ0 hρ0)
  have hstm : ∀ {c' : Nat} {st'}, news[c']? = some st' → st' ∈ Ls.flatten := fun h =>
    List.mem_flatten.mpr ⟨news, List.mem_of_getElem? hnews, List.mem_of_getElem? h⟩
  refine ⟨st0, hstm hst0, by rw [hst01], stands_child E hGM hEs hins hFi hFc hsp hx hJp haiJ hsJ
    hJrel hT0 hco hed hci', fun ρ hρ => ?_⟩
  obtain ⟨ρc, hρc, hρe, hb⟩ := hrd ρ hρ
  obtain ⟨c1, st1, hst1, hst11, ⟨T0', ci'', e', hT0', hco', hci'', -⟩, ys, hys, y, hy, ks, T1,
    hT1, -, hps, hdone⟩ := hstep J ρc (hws ρc hρc)
  obtain ⟨cc, hr1, hr2⟩ := childOut_same hT0 hT0' hco hco'
  have heq : st1.2.1.val = st0.2.1.val := idx_unique hw hnd hci'' hci' hr2 hr1
  have hsp' : SPre (c.path ++ x) (Place.path ρc) :=
    oP_path ((aInst_closed E.hyp (aInst_compose hcway hA')).2.1 ρc (List.mem_append_right _ hρc))
  have hcls : (F = [] ∧ C = []) ∨ ∃ dd, OneClass w C F dd := by
    rcases hJrel with ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  obtain ⟨hcan, hInn, htake⟩ := canon_step_read hT1 hFi hFc hcls hRF hx hsp' hb hdone
  exact ⟨st1, hstm hst1, by rw [hst11], heq, ys, hys, y, hy, ρc, F, C, by rw [hps, hcan], hInn,
    htake, hsp, hρe⟩

/-- A key on the way to a unit has its prefixes on the way. -/
theorem toUnit_prefix {f p s : Key} (h : ToUnit f (p ++ s)) : ToUnit f p := by
  obtain ⟨q, hq, hm⟩ := h
  obtain ⟨a', b', rfl, ha, -⟩ := matches_append hm
  exact ⟨a', (List.prefix_append a' b').trans hq, ha⟩

/-- What a finished walk stands for along a way of the model to `i`: an index that stands for `i`,
and every place read on the way is what an id of a step stands for, from an index wanted when the
index of `i` is. -/
def WayHold (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (ps : List Place)
    (insts : List Usize) (T : List Key) (Es : List (Key × Key × Key))
    (Ls : List (List (Usize × Usize × eval.query.table.IdSet))) (w0 : List Bool) (i : Instance)
    (rs : List Place) : Prop :=
  ∃ j, Stands nodes w heap insts T Es j i ∧ ∀ ρ ∈ rs, ∃ st ∈ Ls.flatten,
    (Wanted w0 Ls.flatten j → Wanted w0 Ls.flatten st.2.1.val) ∧
    ∃ ys, IdSetRep st.2.2 ys ∧ ∃ y ∈ ys, HoldAt ps Es y ρ

include E hok hall hu hleads hlen hGM hw hnd hEs hins hLs hol hwk in
/-- **A finished walk stands for every way of the model toward a named unit** (`WayHold`), by
induction over the way (`AInstanceAt`), one step at a time (`stands_step`), from the root at the
index `0`. -/
theorem stands_way (w0 : List Bool) {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu)
    (h0 : ∃ ci, insts[0]? = some ci ∧ InstanceRep nodes heap ci.val (.mk w.ctx.prog.root [] [])) :
    ∀ {κ : Key} {i : Instance} {rs : List Place}, AInstanceAt w κ i rs → ToUnit fu.1 κ →
      WayHold nodes w heap ps insts T Es Ls w0 i rs
  | _, _, _, .root, _ => by
    obtain ⟨ci, hci, hcr⟩ := h0
    refine ⟨0, ⟨ci, _, [], [], hci, hcr, Or.inl ⟨rfl, fun n hn => ?_⟩, List.nil_prefix,
      fun n hn => ?_, Spells.nil, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun ρ hρ => by simp at hρ⟩
    · obtain ⟨-, -, -, hp⟩ := hn
      simp [Instance.path] at hp
    · obtain ⟨-, -, -, hp⟩ := hn
      simp [Instance.path] at hp
  | _, _, _, @AInstanceAt.app _ p i j n l e rs hi he hm hp, ht => by
    obtain ⟨j0, hst, hrd⟩ := stands_way w0 hn h0 hi (toUnit_prefix ht)
    have hpi : i.path = p := aInst_path hi
    subst hpi
    have hA : ARel w i.path i (i.path ++ [.application n]) j ([] ++ [⟨i.frameOf l, e⟩]) :=
      ARel.app ARel.base he hm hp
    obtain ⟨st, hstm, hst1, hst', hrd'⟩ := stands_step E hok hall hu hleads hlen hGM hw hnd hEs hins
      hLs hol hwk hn hst hi (Or.inl ⟨n, rfl⟩) hA ht
    refine ⟨st.2.1.val, hst', fun ρ hρ => ?_⟩
    have hwj : Wanted w0 Ls.flatten st.2.1.val → Wanted w0 Ls.flatten j0 := fun h =>
      hst1 ▸ Wanted.step hstm h
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨st', h1, h2, h3⟩ := hrd ρ hρ
      exact ⟨st', h1, fun h => h2 (hwj h), h3⟩
    · obtain ⟨st', h1, -, h2, h3⟩ := hrd' ρ (by simpa using hρ)
      exact ⟨st', h1, fun h => h2 ▸ h, h3⟩
  | _, _, _, @AInstanceAt.row _ p i r l' k D m t rs hi hD hmm hr hel hfo hp, ht => by
    obtain ⟨j0, hst, hrd⟩ := stands_way w0 hn h0 hi (toUnit_prefix ht)
    have hpi : i.path = p := aInst_path hi
    subst hpi
    have hA : ARel w i.path i (i.path ++ [.label l', .position k]) r
        ([] ++ [⟨i.frame l', m.expr⟩] ++ t.reads) :=
      ARel.row ARel.base hD hmm hr hel hfo hp
    obtain ⟨st, hstm, hst1, hst', hrd'⟩ := stands_step E hok hall hu hleads hlen hGM hw hnd hEs hins
      hLs hol hwk hn hst hi (Or.inr ⟨l', k, rfl⟩) hA ht
    refine ⟨st.2.1.val, hst', fun ρ hρ => ?_⟩
    have hwj : Wanted w0 Ls.flatten st.2.1.val → Wanted w0 Ls.flatten j0 := fun h =>
      hst1 ▸ Wanted.step hstm h
    rw [List.append_assoc] at hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨st', h1, h2, h3⟩ := hrd ρ hρ
      exact ⟨st', h1, fun h => h2 (hwj h), h3⟩
    · obtain ⟨st', h1, -, h2, h3⟩ := hrd' ρ (by simpa using hρ)
      exact ⟨st', h1, fun h => h2 ▸ h, h3⟩

include hLs hol hwk in
/-- **The own places of the index that stands for an instance**: each, swapped as the index stands
for the instance, is what an id of its own set stands for. -/
theorem own_hold {j : Nat} {i : Instance} (hst : Stands nodes w heap insts T Es j i) :
    ∃ c F C mine ys D, own.val[j]? = some mine ∧ IdSetRep mine ys ∧
      w.ctx.prog.definitions[c.definition]? = some D ∧ WalkInst w c ∧
      ((F = [] ∧ C = [] ∧ i = c) ∨
        ((∃ dd, OneClass w C F dd) ∧ i = rI (swapK F C) c ∧ oI (Below F C) i)) ∧
      ∀ ρc, OwnAt w leads units D c ρc → Place.path ρc = c.path →
        ∃ x ∈ ys, HoldAt ps Es x (rP (swapK F C) ρc) := by
  obtain ⟨ci, c, F, C, hci, hcr, hFi, hFc, -, hsp, hrel⟩ := hst
  have hjl : j < own.val.length := hol ▸ (List.getElem?_eq_some_iff.mp hci).1
  obtain ⟨u, rfl⟩ := exists_index own hjl
  obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine := ⟨_, List.getElem?_eq_getElem hjl⟩
  obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ci0, I, D, W1, heap1, ps1, chs, h1, h2, h3, h4, -, h6, ⟨ys, hys, -⟩, h8, -⟩ :=
    hwk u mine news hmine hnews
  rw [hci] at h1
  cases h1
  have hIc : c = I := (Lists.instanceFun h2 c hcr).symm
  subst hIc
  refine ⟨c, F, C, mine, ys, D, hmine, hys, h4, h3, hrel, fun ρc hown hpc => ?_⟩
  obtain ⟨x, hx, hpx⟩ := (h8 ρc).mpr hown
  rw [idsOf_eq hys] at hx
  have hFP : (Place.path ρc).take F.length = F := by
    rw [hpc]
    exact (List.prefix_iff_eq_take.mp hFc).symm
  exact ⟨x, hx, ρc, F, C, getElem?_of_prefix h6 hpx, hpc ▸ hFi, hFP, hsp, rfl⟩

include E hok hall hu hleads hlen in
/-- **The list of a row on the way to a named unit leads to a unit** (`RowLead`): the row's site is
a prefix of the key of the unit. -/
theorem rowLead_key {fu : Key × Nat × Nat × Int} (hn : NamedUnit w d l fu) {q rest : Key}
    {l' j : Nat} (hq : fu.1 = q ++ [.label l', .position j] ++ rest) {κ : Key} {i : Instance}
    {rs : List Place} (hi : AInstanceAt w κ i rs) (hκ : Key.Matches κ q) {D : Definition}
    {m : MemberDecl} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l' = some m) (hr : w.RowsRead i l' m) : RowLead leads m := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨-, dd0, hs0, -⟩ := named_units hn
  set K := q ++ [Segment.label l', .position j] with hK
  have hKp : K <+: fu.1 := by rw [hq]; exact List.prefix_append _ _
  have hKl : ∀ q0 l'', K ≠ q0 ++ [.label l''] := by
    intro q0 l'' h
    have := congrArg List.getLast? h
    simp [hK] at this
  obtain ⟨f', hsK, -⟩ := site_back (U := fun _ => True) ((hsr _ _).mp hs0) hKp hKl
  have hsK' : w.ctx.evidence.site K = some f' := (hsr _ _).mpr hsK
  have hmK : Key.Matches K K := Key.matches_self (site_no_zero hsK)
  have hL := lead_of_named E hok hall hu hleads hlen
    (fun κ0 l'' h => hKl κ0 l'' h) hmK hsK' hn ⟨K, hKp, hmK⟩
  obtain ⟨d0, D0, m0, hs0', hD0, hm0, hty⟩ := FramesSitedProof.site_row_inv hsr hsK'
  have hMS := (region_inst (aInst_region E hi ⟨q, d0, hκ, hs0'⟩).1).1
  have hd0 : d0 = i.definition := hMS q (by rw [aInst_path hi]; exact hκ) d0 hs0'
  subst hd0
  rw [hD] at hD0
  cases hD0
  rw [hm] at hm0
  cases hm0
  obtain ⟨fb, hfb, -⟩ := rowsRead_given E.hyp hi hD hm hr
  refine ⟨f', hty, hL, ?_⟩
  rw [hfb]
  trivial


include E hok hall hu hleads hlen hGM hw hnd hEs hins hLs hol hwk in
/-- **Completeness of a finished walk**: a `Globals` whose places hold the own places of the
instances and the places of the steps to wanted instances, and whose edges are those of the walk,
stands for every global read of the member (`GlobalRead -> GlobalsHold`). A read on the way to a
named unit is what an id of a step from the index of the instance on the way stands for
(`stands_way`); the size or the list at its end is an own place of the index that stands for the
instance there (`own_hold`), which is so wanted, and so is every step on the way. -/
theorem globals_complete (w0 : List Bool)
    (hw0 : ∀ (j : Nat) b, w0[j]? = some b →
      ∃ s ys, own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty)
    (hw0l : w0.length = own.val.length)
    (h0 : ∃ ci, insts[0]? = some ci ∧ InstanceRep nodes heap ci.val (.mk w.ctx.prog.root [] []))
    {P : List Nat}
    (hPo : ∀ (j : Nat) s ys, own.val[j]? = some s → IdSetRep s ys → ∀ x ∈ ys, x ∈ P)
    (hPs : ∀ st ∈ Ls.flatten, Wanted w0 Ls.flatten st.2.1.val → ∀ ys, IdSetRep st.2.2 ys →
      ∀ x ∈ ys, x ∈ P)
    {ρ : Place} (h : GlobalRead w d l ρ) : GlobalsHold ps P Es ρ := by
  obtain ⟨D, m, rv, fu, rs, hD, hm, hsh, hf, hur, hρ⟩ := h
  have hn : NamedUnit w d l fu := ⟨D, m, rv, hD, hm, hsh, hf⟩
  -- the end of a way: an own place of the index of its instance
  have hfin : ∀ {κ : Key} {i : Instance} {rs0 : List Place} {ρe : Place},
      AInstanceAt w κ i rs0 → ToUnit fu.1 κ →
      (∀ (j : Nat), Stands nodes w heap insts T Es j i →
        ∃ mine ys, own.val[j]? = some mine ∧ IdSetRep mine ys ∧ ∃ x ∈ ys, HoldAt ps Es x ρe) →
      ∀ ρ ∈ rs0 ++ [ρe], GlobalsHold ps P Es ρ := by
    intro κ i rs0 ρe hi ht hend ρ hρ
    obtain ⟨j, hst, hrd⟩ := stands_way E hok hall hu hleads hlen hGM hw hnd hEs hins hLs hol hwk
      w0 hn h0 hi ht
    obtain ⟨mine, ys, hmine, hys, x, hx, hhx⟩ := hend j hst
    have hwj : Wanted w0 Ls.flatten j := by
      have hjl : j < w0.length := hw0l ▸ (List.getElem?_eq_some_iff.mp hmine).1
      obtain ⟨b, hb⟩ : ∃ b, w0[j]? = some b := ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨s', ys', hs', hys', hbe⟩ := hw0 j b hb
      rw [hmine] at hs'
      cases hs'
      rw [idSetRep_same hys' hys] at hbe
      have hb' : b = true := by
        rw [hbe]
        cases ys with
        | nil => simp at hx
        | cons a t => rfl
      subst hb'
      exact Wanted.own hb
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨st, hstm, hstw, ys', hys', y, hy, hhy⟩ := hrd ρ hρ
      exact globalsHold_of_holdAt (hPs st hstm (hstw hwj) ys' hys' y hy) hhy
    · simp only [List.mem_singleton] at hρ
      subst hρ
      exact globalsHold_of_holdAt (hPo j mine ys hmine hys x hx) hhx
  have hsr := Ctx.sitesRight w.ctx
  cases hur with
  | @size _ κ i rs0 hκ hi =>
    refine hfin hi ⟨fu.1, List.prefix_refl _, hκ⟩ (fun j hst => ?_) ρ hρ
    obtain ⟨c, F, C, mine, ys, D', hmine, hys, hD', ⟨⟨rsC, hcway⟩, hsc⟩, hrel, hown⟩ :=
      own_hold hLs hol hwk hst
    refine ⟨mine, ys, hmine, hys, ?_⟩
    obtain ⟨hg, dd0, hs0, hmem⟩ := named_units hn
    simp only [hg, ↓reduceIte] at hu
    obtain ⟨xu, hxu, hxv⟩ := List.mem_map.mp (hu ▸ hmem)
    simp only [vals3, Prod.mk.injEq] at hxv
    obtain ⟨hx1, hx2, hx3⟩ := hxv
    have hidef : i.definition = c.definition := by
      rcases hrel with ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩ <;> simp
    have hdi : dd0 = i.definition :=
      (region_inst (aInst_region E hi ⟨fu.1, dd0, hκ, hs0⟩).1).1 fu.1
        (by rw [aInst_path hi]; exact hκ) dd0 hs0
    obtain ⟨d', hd'⟩ := sited_iff.mp hsc
    have hdc : d' = c.definition :=
      (region_inst (aInst_region E hcway hsc).1).1 _ (matches_zeroToOne _) d' hd'
    have hsite : w.ctx.evidence.site (Demand.zeroToOne c.path) = some xu.1.val := by
      rw [hd', hdc, ← hidef, ← hdi, hx1]
    obtain ⟨x, hx, hhx⟩ := hown ⟨c.sizeFrame, .sizeOf xu.2.1.val xu.2.2.val⟩
      (Or.inl ⟨xu.1, hsite, xu, hxu, rfl, rfl⟩) rfl
    refine ⟨x, hx, ?_⟩
    rw [hx2, hx3] at hhx
    rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, -⟩
    · rwa [rP_swap_nil] at hhx
    · simpa [rP] using hhx
  | @list _ κ q rest i rs0 l' jj D0 m0 hq hκ hi hD0 hm0 hr =>
    have ht : ToUnit fu.1 κ := ⟨q, by rw [hq, List.append_assoc]; exact List.prefix_append _ _, hκ⟩
    refine hfin hi ht (fun j hst => ?_) ρ hρ
    obtain ⟨c, F, C, mine, ys, D', hmine, hys, hD', ⟨⟨rsC, hcway⟩, hsc⟩, hrel, hown⟩ :=
      own_hold hLs hol hwk hst
    refine ⟨mine, ys, hmine, hys, ?_⟩
    have hidef : i.definition = c.definition := by
      rcases hrel with ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩ <;> simp
    rw [← hidef, hD0] at hD'
    cases hD'
    obtain ⟨mi, hmi, hget, hml, hfi⟩ := member_idx hm0
    have hRL := rowLead_key E hok hall hu hleads hlen hn hq hi hκ hD0 hm0 hr
    obtain ⟨d', hd'⟩ := sited_iff.mp hsc
    have hsite : (w.ctx.evidence.site (Demand.zeroToOne c.path)).isSome = true := by
      rw [hd']
      rfl
    have hrc : w.RowsRead c l' m0 := by
      rcases hrel with ⟨-, -, rfl⟩ | ⟨⟨dd, hcl⟩, rfl, hoi⟩
      · exact hr
      · have hW := E.wlaws hcl.symm
        have := rowsRead_ren hW hoi hr
        rwa [rI_rI hW.laws.inv] at this
    obtain ⟨x, hx, hhx⟩ := hown ⟨c.frame m0.label, m0.expr⟩
      (Or.inr ⟨m0, ⟨mi, hmi, hget, hsite, hRL, hfi⟩, m0, hml ▸ hm0, hml ▸ hrc, rfl⟩) rfl
    refine ⟨x, hx, ?_⟩
    rw [hml] at hhx
    rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, -⟩
    · rwa [rP_swap_nil] at hhx
    · simpa [rP] using hhx


end Step

end Lemma.Link.QueryWorld
