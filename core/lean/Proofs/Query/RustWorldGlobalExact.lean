module
public import Proofs.Query.RustWorldGlobalTour
public import Proofs.Query.RustWorldGlobalWanted
public import Proofs.QueryRenameRead
public import Proofs.QueryClosure

/-! Part C9d of goal 5: toward the exactness of `World::global_reads_of` (`GlobalRead ↔
GlobalsHold`). The global reads of a member are closed under the swap of two roots of one class
(`globalRead_swap`) and so under the swaps of a canonical place, both ways (`globalRead_canonOf`,
`globalRead_of_canonOf`); the roots that the edges of a walk spell for a first root are of its
class (`spells_class`); so every place a `Globals` stands for is a global read when its places are
(`globalsHold_sound`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.RoomUnit

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The global reads under the swap of two roots of one class -/

/-- **The global reads of a member are closed under the swap of two roots of one class.** -/
theorem globalRead_swap (E : Env w A L) {R1 R2 : Key} {dd : Nat} (hc : OneClass w R1 R2 dd)
    {d l : Nat} {ρ : Place} (h : GlobalRead w d l ρ) :
    GlobalRead w d l (rP (swapK R1 R2) ρ) := by
  obtain ⟨D, m, rv, f, rs, hD, hm, hsh, hf, hu, hρ⟩ := h
  obtain ⟨f', rs', hu', hρ', h2, hsite⟩ := unitRead_swap E.hyp (E.wlaws hc) hc E.openKey hu hρ
  obtain ⟨rv', hsh', hf'⟩ := shape_swap hf h2 hsite hsh
  exact ⟨D, m, rv', f', rs', hD, hm, hsh', hf', hu', hρ'⟩

/-- **The global reads hold the canonical place of a place they hold** (its swaps are of roots of
one class). -/
theorem globalRead_canonOf (E : Env w A L) {d l : Nat} :
    ∀ (ks : List (Key × Key)) (π : Place), SwapsOk w ks π → GlobalRead w d l π →
      GlobalRead w d l (canonOf ks π)
  | [], _, _, h => h
  | s :: ss, π, hs, h => by
    obtain ⟨⟨dd, hc⟩, -, -, hss⟩ := hs
    exact globalRead_canonOf E ss _ hss (globalRead_swap E hc h)

/-- **The global reads hold a place whose canonical place they hold.** -/
theorem globalRead_of_canonOf (E : Env w A L) {d l : Nat} :
    ∀ (ks : List (Key × Key)) (π : Place), SwapsOk w ks π → GlobalRead w d l (canonOf ks π) →
      GlobalRead w d l π
  | [], _, _, h => h
  | s :: ss, π, hs, h => by
    obtain ⟨⟨dd, hc⟩, hW, -, hss⟩ := hs
    have h1 := globalRead_swap E hc (globalRead_of_canonOf E ss _ hss h)
    rwa [rP_rP hW.laws.inv] at h1

/-! ## The roots that the edges spell -/

/-- **A root below one root of a class, with the same part below the other, is of its class.** -/
theorem oneClass_shift (E : Env w A L) {C F : Key} {dd dd' : Nat} (hc : OneClass w C F dd')
    {rel : Key} (hr : IsRoot w (F ++ rel) dd) : OneClass w (C ++ rel) (F ++ rel) dd := by
  refine ⟨isRoot_shift E hc.symm hr, hr, ?_, ⟨fun h => reached_swap E hc h,
    fun h => reached_swap E hc.symm h⟩⟩
  rw [rows_append hc.root1.last, rows_append hc.root2.last, hc.rows]

/-- **The roots that the edges spell for a first root are of its class**, or the empty key spells
itself. -/
theorem spells_class (Ev : Env w A L) {E : List (Key × Key × Key)} (hE : EdgesOk w E) {F C : Key}
    (h : Spells E F C) : (F = [] ∧ C = []) ∨ ∃ dd, OneClass w C F dd := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @edge F0 rel T C0 _ he ih =>
    obtain ⟨-, dd, hc⟩ := hE F0 rel T he
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨dd', hc'⟩
    · exact ⟨dd, by simpa using hc⟩
    · exact ⟨dd, oneClass_trans Ev (oneClass_shift Ev hc' hc.root1) hc⟩

/-- **A `Globals` stands only for global reads** when its places are global reads and its edges are
those of a walk. -/
theorem globalsHold_sound (Ev : Env w A L) {d l : Nat} {ps : List Place} {P : List Nat}
    {E : List (Key × Key × Key)} (hE : EdgesOk w E)
    (hP : ∀ x ∈ P, ∀ π, ps[x]? = some π → GlobalRead w d l π) {ρ : Place}
    (h : GlobalsHold ps P E ρ) : GlobalRead w d l ρ := by
  obtain ⟨x, hx, π, n, C, hπ, -, hs, rfl⟩ := h
  have hg := hP x hx π hπ
  rcases spells_class Ev hE hs with ⟨h1, rfl⟩ | ⟨dd, hc⟩
  · rw [h1]
    have hid : swapK ([] : Key) [] = fun k => k := by
      funext k
      rw [swap_one (List.nil_prefix)]
      simp
    rw [hid, Closure.rP_id]
    exact hg
  · exact globalRead_swap Ev hc.symm hg

/-! ## Reading a unit from an instance on -/

/-- A way from an instance on, and a way on from there. -/
theorem aRel_trans {p0 p1 : Key} {i0 i1 : Instance} {rsA : List Place}
    (hA : ARel w p0 i0 p1 i1 rsA) :
    ∀ {p : Key} {i : Instance} {rsB : List Place}, ARel w p1 i1 p i rsB →
      ARel w p0 i0 p i (rsA ++ rsB)
  | _, _, _, .base => by simpa using hA
  | _, _, _, .app hi he h hp => by
    rw [← List.append_assoc]
    exact .app (aRel_trans hA hi) he h hp
  | _, _, _, .row hi hD hmm hr ht h hp => by
    rw [← List.append_assoc, ← List.append_assoc]
    exact .row (aRel_trans hA hi) hD hmm hr ht h hp

/-- The key of a way from an instance on extends the key it starts at. -/
theorem aRel_prefix {p0 : Key} {i0 : Instance} :
    ∀ {p : Key} {i : Instance} {rs : List Place}, ARel w p0 i0 p i rs → p0 <+: p
  | _, _, _, .base => List.prefix_refl _
  | _, _, _, .app hi _ _ _ => (aRel_prefix hi).trans (List.prefix_append _ _)
  | _, _, _, .row hi _ _ _ _ _ _ => (aRel_prefix hi).trans (List.prefix_append _ _)

/-- **What reading the unit `f` reads from the instance `I` on** (`UnitReads` from `I`): the places
on a way from `I` to an instance at a key that matches its key and its size there, or the places
on a way from `I` to a row on its key and the list of that row. -/
def RelRead (w : World) (I : Instance) (f : Key × Nat × Nat × Int) (rsb : List Place) : Prop :=
  ∃ κ i rs1, ARel w I.path I κ i rs1 ∧
    ((Key.Matches κ f.1 ∧ rsb = rs1 ++ [⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩]) ∨
      ∃ (q rest : Key) (l' j : Nat) (D : Definition) (m : MemberDecl),
        f.1 = q ++ [.label l', .position j] ++ rest ∧ Key.Matches κ q ∧
        w.ctx.prog.definitions[i.definition]? = some D ∧ D.member l' = some m ∧
        w.RowsRead i l' m ∧ rsb = rs1 ++ [⟨i.frame l', m.expr⟩])

/-- **A way to `I` and what reading a unit reads from `I` on is what reading the unit reads.** -/
theorem relRead_compose {I : Instance} {rs : List Place} (hI : AInstanceAt w I.path I rs)
    {f : Key × Nat × Nat × Int} {rsb : List Place} (h : RelRead w I f rsb) :
    UnitReads w f (rs ++ rsb) := by
  obtain ⟨κ, i, rs1, hA, ⟨hm, rfl⟩ | ⟨q, rest, l', j, D, m, hq, hm, hD, hmm, hr, rfl⟩⟩ := h
  · rw [← List.append_assoc]
    exact .size hm (aInst_compose hI hA)
  · rw [← List.append_assoc]
    exact .list hq hm (aInst_compose hI hA) hD hmm hr

/-- What reading a unit reads from an instance one step below `I` on, with the places of the step
before, is what it reads from `I` on. -/
theorem relRead_step {I J : Instance} {rsA : List Place} (hA : ARel w I.path I J.path J rsA)
    {f : Key × Nat × Nat × Int} {rsb : List Place} (h : RelRead w J f rsb) :
    RelRead w I f (rsA ++ rsb) := by
  obtain ⟨κ, i, rs1, hB, hu⟩ := h
  refine ⟨κ, i, rsA ++ rs1, aRel_trans hA hB, ?_⟩
  rcases hu with ⟨hm, rfl⟩ | ⟨q, rest, l', j, D, m, hq, hm, hD, hmm, hr, rfl⟩
  · exact Or.inl ⟨hm, by simp⟩
  · exact Or.inr ⟨q, rest, l', j, D, m, hq, hm, hD, hmm, hr, by simp⟩

/-- **What reading a unit reads from a root on, swapped, is what reading a unit at the shifted key
reads from a root of its class on**, a unit with the same name at a site of the same definition. -/
theorem relRead_swap (E : Env w A L) {Ra Rb : Key} {dd : Nat} (hc : OneClass w Ra Rb dd)
    {f : Key × Nat × Nat × Int} {rsb : List Place} (h : RelRead w (.mk dd Ra []) f rsb) :
    ∃ f', f'.2 = f.2 ∧ (∀ d, w.ctx.evidence.site f.1 = some d → w.ctx.evidence.site f'.1 = some d) ∧
      RelRead w (.mk dd Rb []) f' (rsb.map (rP (swapK Ra Rb))) := by
  have hW := E.wlaws hc
  obtain ⟨κ, i, rs1, hA, hu⟩ := h
  have hK0 : oI (Below Ra Rb) (.mk dd Ra []) :=
    (oI_mk _ _ _ _).2 ⟨Or.inl (List.prefix_refl _), by simp⟩
  obtain ⟨hiK, -, hA'⟩ := aRel_ren hW hK0 (rfl : (Instance.mk dd Ra []).path = Ra) hA
  have hroot : rI (swapK Ra Rb) (.mk dd Ra []) = .mk dd Rb [] := by
    simp [rI, rArgs, swap_root]
  have hp : (Instance.mk dd Ra []).path = Ra := rfl
  rw [hroot, hp, swap_root] at hA'
  rw [hp] at hA
  obtain ⟨x, rfl⟩ := aRel_prefix hA
  rw [swap_below] at hA'
  rcases hu with ⟨hm, rfl⟩ | ⟨q, rest, l', j, D, m, hq, hm, hD, hmm, hr, rfl⟩
  · obtain ⟨k', hm', hs'⟩ := key_shift hc.root1 hc.root2 E.openKey hm
    refine ⟨(k', f.2), rfl, fun d hs => by simpa using hs' [] d (by simpa using hs), _, _, _, hA',
      Or.inl ⟨hm', ?_⟩⟩
    simp [rP]
  · obtain ⟨k', hm', hs'⟩ := key_shift hc.root1 hc.root2 E.openKey hm
    refine ⟨(k' ++ [.label l', .position j] ++ rest, f.2), rfl, fun d hs => ?_, _, _, _, hA',
      Or.inr ⟨k', rest, l', j, D, m, rfl, hm', by rw [rI_definition]; exact hD, hmm,
        rowsRead_ren hW hiK hr, ?_⟩⟩
    · rw [hq, List.append_assoc] at hs
      rw [List.append_assoc]
      exact hs' _ d hs
    · simp [rP]

/-- **A unit named by the shape of a member stays named when its key moves to a site of the same
definition.** -/
theorem namedUnit_move {d l : Nat} {f f' : Key × Nat × Nat × Int} (h : NamedUnit w d l f)
    (h2 : f'.2 = f.2)
    (hs : ∀ dd, w.ctx.evidence.site f.1 = some dd → w.ctx.evidence.site f'.1 = some dd) :
    NamedUnit w d l f' := by
  obtain ⟨D, m, rv, hD, hm, hsh, hn⟩ := h
  obtain ⟨rv', hsh', hn'⟩ := shape_swap hn h2 hs hsh
  exact ⟨D, m, rv', hD, hm, hsh', hn'⟩

/-- **An instance on the way to a unit that the shape of the member names**: what reading such a
unit reads from it on. -/
def Down (w : World) (d l : Nat) (I : Instance) : Prop :=
  ∃ f rsb, NamedUnit w d l f ∧ RelRead w I f rsb

/-- An instance one step above an instance on the way to a unit is on the way to it. -/
theorem down_step {d l : Nat} {I J : Instance} {rsA : List Place}
    (hA : ARel w I.path I J.path J rsA) (h : Down w d l J) : Down w d l I :=
  let ⟨f, rsb, hn, hr⟩ := h
  ⟨f, rsA ++ rsb, hn, relRead_step hA hr⟩

/-- A root of the class of a root on the way to a unit is on the way to a unit. -/
theorem down_swap (E : Env w A L) {Ra Rb : Key} {dd d l : Nat} (hc : OneClass w Ra Rb dd)
    (h : Down w d l (.mk dd Ra [])) : Down w d l (.mk dd Rb []) := by
  obtain ⟨f, rsb, hn, hr⟩ := h
  obtain ⟨f', h2, hs, hr'⟩ := relRead_swap E hc hr
  exact ⟨f', _, namedUnit_move hn h2 hs, hr'⟩

/-- **A place on a way to an instance on the way to a unit is a global read.** -/
theorem globalRead_of_down {d l : Nat} {I : Instance} {rs : List Place}
    (hI : AInstanceAt w I.path I rs) (h : Down w d l I) {ρ : Place} (hρ : ρ ∈ rs) :
    GlobalRead w d l ρ := by
  obtain ⟨f, rsb, ⟨D, m, rv, hD, hm, hsh, hn⟩, hr⟩ := h
  exact ⟨D, m, rv, f, _, hD, hm, hsh, hn, relRead_compose hI hr, List.mem_append_left _ hρ⟩

/-- **A place that reading a unit reads from an instance on is a global read.** -/
theorem globalRead_of_rel {d l : Nat} {I : Instance} {rs : List Place}
    (hI : AInstanceAt w I.path I rs) {f : Key × Nat × Nat × Int} (hn : NamedUnit w d l f)
    {rsb : List Place} (hr : RelRead w I f rsb) {ρ : Place} (hρ : ρ ∈ rsb) :
    GlobalRead w d l ρ := by
  obtain ⟨D, m, rv, hD, hm, hsh, hn⟩ := hn
  exact ⟨D, m, rv, f, _, hD, hm, hsh, hn, relRead_compose hI hr, List.mem_append_right _ hρ⟩

/-! ## The own places of an instance of the walk -/

/-- **A unit nameable at a key is named by a value of the shape of the member**, when such a value
exists (`Gate`): the value with the unit added at the exponent `0`. -/
theorem named_of_nameable {d l : Nat} (hg : Closure.Gate w.ctx d l) {p : Key} {m u : Nat}
    (hn : Hnf.Nameable w.ctx d l p m u) : NamedUnit w d l (p, m, u, 0) := by
  obtain ⟨dd, e, hs, hsz, hrk⟩ := hn
  obtain ⟨D, mm, dim, hD, hmm, hdim, n, fs, hsh⟩ := hg
  cases hsh with
  | amount h hf hu hd =>
    have hsh' : Shape w.ctx d l (.elem (.measure (.dimension dim)))
        (.amount n (fs ++ [(p, m, u, 0)])) := by
      refine .amount h (by simp) ?_ ?_
      · intro f' hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · exact hu f' hf'
        · rw [List.mem_singleton.mp hf']
          exact ⟨dd, e, hs, hsz, hrk⟩
      · rw [← hd]
        simp [Program.factorsDim]
    obtain ⟨rv, h1, h2⟩ := amount_names hdim hsh' (.amount (f := (p, m, u, 0)) (by simp))
    exact ⟨D, mm, rv, hD, hmm, h1, h2⟩

/-- **An own place of an instance of the walk is read from it on, reading a unit that the shape of
the member names**: a size of a unit at its site (`UnitReads.size` at its own key), or the list of
a member walked (`UnitReads.list`, a unit below a row of it). -/
theorem own_rel (E : Env w A L) {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map RoomUnit.vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then Hnf.nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ []) {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {I : Instance} {rs0 : List Place} (hpar : AInstanceAt w I.path I rs0) (hsit : Sited w I.path)
    {D : Definition} (hD : w.ctx.prog.definitions[I.definition]? = some D) {ρ : Place}
    (h : OwnAt w leads units D I ρ) :
    ∃ f rsb, NamedUnit w d l f ∧ RelRead w I f rsb ∧ ρ ∈ rsb := by
  have hsr := Ctx.sitesRight w.ctx
  rcases h with ⟨sd, hsd, x, hx, hx1, rfl⟩ | ⟨mm, ⟨mi, -, hmi, hgo⟩, m, hm, hrr, rfl⟩
  · by_cases hg : NUGate w.ctx.prog w.ctx.ann d l
    · simp only [hg, ↓reduceIte] at hu
      have hxn : RoomUnit.vals3 x ∈ Hnf.nameableUnits w.ctx.prog w.ctx.ann d l :=
        hu ▸ List.mem_map_of_mem hx
      obtain ⟨p, ⟨dd, e, hs, hsz, hrk⟩, hs'⟩ := (mem_nameableUnits w.ctx d l _).mp hxn
      rw [hs] at hs'
      simp only [RoomUnit.vals3, Option.some.injEq] at hs'
      have hN : Hnf.Nameable w.ctx d l (zeroToOne I.path) x.2.1.val x.2.2.val :=
        ⟨dd, e, by rw [hsd, hs', hx1], hsz, hrk⟩
      have hG := gate_of_units w.ctx d l hg (List.ne_nil_of_mem hxn)
      exact ⟨_, _, named_of_nameable hG hN, ⟨I.path, I, [], .base,
        Or.inl ⟨matches_zeroToOne _, rfl⟩⟩, by simp⟩
    · simp only [hg, ↓reduceIte] at hu
      exact absurd (List.map_eq_nil_iff.mp hu) hne
  · have hmm := member_of_memGo hmi hgo
    rw [hm] at hmm
    cases hmm
    obtain ⟨-, ⟨fr, hty, hlf, hgv⟩, -⟩ := hgo
    obtain ⟨q0, dd, hm0, hs0⟩ := hsit
    have hMS := (region_inst (aInst_region E hpar ⟨q0, dd, hm0, hs0⟩).1).1
    have hdd : dd = I.definition := hMS q0 hm0 dd hs0
    subst hdd
    have hS0 := (hsr q0 _).mp hs0
    have hq : w.ctx.evidence.site (q0 ++ [.label mm.label, .position 1]) = some fr :=
      (hsr _ _).mpr (.row hS0 hD hm hgv hty (le_refl 1))
    have hmJ : Key.Matches (I.path ++ [.label mm.label, .position 0])
        (q0 ++ [.label mm.label, .position 1]) :=
      List.rel_append hm0 (.cons rfl (.cons ⟨1, rfl, le_refl _⟩ .nil))
    obtain ⟨fu, hfu, q', hq', hmq⟩ := named_of_lead hok hall hu hne hleads hlf hmJ hq
    obtain ⟨a', b', rfl, ha', hb'⟩ := matches_append hmq
    obtain ⟨rest, hrest⟩ := hq'
    cases hb' with
    | cons h1 hb2 =>
      cases hb2 with
      | cons h2 hb3 =>
        cases hb3
        obtain ⟨j, rfl, -⟩ := h2
        simp only [Segment.Matches] at h1
        subst h1
        refine ⟨fu, _, hfu, ⟨I.path, I, [], .base, Or.inr ⟨a', rest, mm.label, j, D, mm, ?_, ha',
          hD, hm, hrr, rfl⟩⟩, by simp⟩
        rw [← hrest]

/-! ## Wanted instances are on the way to a unit -/

/-- **A wanted instance of the walk is on the way to a unit**, for every instance that its index
stands for (`Inst`): an instance with own places is (`hown`), and a step to an instance on the way
to a unit is from one (`hstep`). -/
theorem down_of_wanted {w0 : List Bool} {steps : List (Usize × Usize × eval.query.table.IdSet)}
    {d l : Nat} (Inst : Nat → Instance → Prop)
    (hown : ∀ j, w0[j]? = some true → ∀ I, Inst j I → Down w d l I)
    (hstep : ∀ st ∈ steps, ∀ I, Inst st.1.val I →
      (∀ I', Inst st.2.1.val I' → Down w d l I') → Down w d l I) {j : Nat}
    (h : Wanted w0 steps j) : ∀ I, Inst j I → Down w d l I := by
  induction h with
  | own h => exact hown _ h
  | step hs _ ih => exact fun I hI => hstep _ hs I hI ih

/-- **A step from `I` to the instance `J` one part below it, whose canonical instance is on the
way to a unit, is from an instance on the way to a unit**: the canonical instance is `J` itself, or
the row at a root of the class of the root `J` (`down_swap`). -/
theorem down_of_child (E : Env w A L) {d l : Nat} {I J c : Instance} {rsA : List Place}
    (hA : ARel w I.path I J.path J rsA)
    (hc : c = J ∨ ∃ dd R F, J = .mk dd R [] ∧ c = .mk dd F [] ∧ OneClass w F R dd)
    (h : Down w d l c) : Down w d l I := by
  rcases hc with rfl | ⟨dd, R, F, rfl, rfl, hcl⟩
  · exact down_step hA h
  · exact down_step hA (down_swap E hcl h)

/-! ## The places of the walk are global reads -/

/-- **An own place of an instance of the walk is a global read.** -/
theorem globalRead_of_own (E : Env w A L) {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map RoomUnit.vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then Hnf.nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ []) {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {I : Instance} (hI : WalkInst w I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D) {ρ : Place}
    (h : OwnAt w leads units D I ρ) : GlobalRead w d l ρ := by
  obtain ⟨⟨rs0, hpar⟩, hsit⟩ := hI
  obtain ⟨f, rsb, hn, hr, hρ⟩ := own_rel E hok hall hu hne hleads hpar hsit hD h
  exact globalRead_of_rel hpar hn hr hρ

/-- **The canonical place of a place that a step of the walk reads, to an instance whose
canonical instance is on the way to a unit, is a global read.** -/
theorem globalRead_of_step (E : Env w A L) {d l : Nat} {I J c : Instance} {rs0 rsA : List Place}
    (hpar : AInstanceAt w I.path I rs0) (hA : ARel w I.path I J.path J rsA)
    (hc : c = J ∨ ∃ dd R F, J = .mk dd R [] ∧ c = .mk dd F [] ∧ OneClass w F R dd)
    (h : Down w d l c) {ρ : Place} (hρ : ρ ∈ rsA) {ks : List (Key × Key)} (hks : SwapsOk w ks ρ) :
    GlobalRead w d l (canonOf ks ρ) := by
  have hJ : Down w d l J := by
    rcases hc with rfl | ⟨dd, R, F, rfl, rfl, hcl⟩
    · exact h
    · exact down_swap E hcl h
  exact globalRead_canonOf E ks ρ hks
    (globalRead_of_down (aInst_compose hpar hA) hJ (List.mem_append_right _ hρ))

end Lemma.Link.QueryWorld
