module
public import Proofs.Query.RustWorldGlobalExact
public import Proofs.Query.RustWorldGlobalDet

/-! Part C9d of goal 5: the places of a finished global walk are global reads. The canonical child
of a step is the child itself or a root of the class of its root (`childOut_rel`); a recorded step
gives a way from its instance to its child and the canonical places of what it reads
(`walked_step`); a wanted instance is on the way to a unit (`down_of_tour`); so the own places of
the instances and the places of the steps to wanted instances are global reads
(`own_place_sound`, `step_place_sound`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {w : World} {A : Annotations} {L : Limits}

/-- **The canonical child of `canonical_child`** is the child, or, when the child is a root, the
row at the first root met of its class. -/
theorem childOut_rel {nodes : List ir.program.Node} (E : Env w A L) {T0 T' : List Key}
    (hT : T0 <+: T') (hGM : GoodMet w T') {Kp : Key} {I : Instance} {rs : List Place}
    (hai : AInstanceAt w I.path I rs) (hsI : Sited w I.path)
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {heap : eval.heap.Heap} {ci : Usize} {e : Option (Usize × Usize × Usize)}
    (hco : ChildOut nodes w T0 Kp I heap (ci, e)) :
    ∃ c, InstanceRep nodes heap ci.val c ∧
      (c = I ∨ ∃ dd R F, I = .mk dd R [] ∧ c = .mk dd F [] ∧ OneClass w F R dd) := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := hco
  by_cases hle : cb ≤ pb
  · exact ⟨I, (h1 hle).2, Or.inl rfl⟩
  · have hlt : pb < cb := by omega
    obtain ⟨hInT, hi, -⟩ := h2 hlt
    obtain ⟨hrR, hcbl, -⟩ := child_root hstep hp hc hlt
    have hRI : I.path.take cb = I.path := by rw [hcbl, List.take_length]
    obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsI hrR
    rw [hRI] at hIsR hInT hi
    rw [← firstMet_pre hT hInT] at hi
    by_cases hrep : firstMet w T' I.path = I.path
    · rw [hrep] at hi
      simp only [↓reduceIte] at hi
      exact ⟨I, hi, Or.inl rfl⟩
    · simp only [hrep, ↓reduceIte] at hi
      set R' := firstMet w T' I.path with hR'
      have hOne : OneClass w I.path R' dd := (firstMet_choice E (goodMet_roots hGM)).rep _ dd hIsR
      have hI : I = .mk dd I.path [] := root_inst E.hyp hIsR E.openKey hai
      have hJ : rI (swapK I.path R') I = .mk dd R' [] := by
        have h0 : ∀ p, I = .mk dd p [] → rI (swapK p R') I = .mk dd R' [] := by
          rintro p rfl
          simp only [rI, rArgs, Instance.mk.injEq, true_and, and_true]
          exact swap_root
        exact h0 _ hI
      rw [hJ] at hi
      exact ⟨.mk dd R' [], hi, Or.inr ⟨dd, I.path, R', hI, rfl, hOne.symm⟩⟩

/-- **The keys of edges with the keys `EdgesOk` asks are `EdgesOk`.** -/
theorem edgesOk_of_rep {heap : eval.heap.Heap} {es : List (Usize × Usize × Usize)}
    {E : List (Key × Key × Key)}
    (hf : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es E)
    {T : List Key} (hk : ∀ e ∈ es, EdgeKeyOk w T heap e) : EdgesOk w E := by
  induction hf with
  | nil => intro F rel F' h; cases h
  | @cons e k es' E' hek _ ih =>
    intro F rel F' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨F0, rel0, F0', h1, h2, h3, h4, h5⟩ := hk e (by simp)
      obtain ⟨k1, k2, k3⟩ := hek
      have e1 := pathRep_fun h1 k1
      have e2 := pathRep_fun h2 k2
      have e3 := pathRep_fun h3 k3
      subst e1 e2 e3
      exact ⟨h4, h5.1⟩
    · exact ih (fun e he => hk e (by simp [he])) F rel F' hm

section Walk

variable {nodes : List ir.program.Node} {d l : Nat}
  {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {units : List (Usize × Usize × Usize)}
  {leads : List Bool}

/-- **A step that the walk recorded for its instance `j`**: the instance `I` at `j`, a way from it
to the child `J` one part below it, the canonical child at the target of the step (`childOut_rel`),
and every id of the step the canonical place of a place on a way from `I` to `J`. -/
theorem walked_step (E : Env w A L)
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ [])
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {T : List Key} (hGM : GoodMet w T) {heap : eval.heap.Heap} {ps : List Place}
    {insts : List Usize} {gedges : List (Usize × Usize × Usize)} {j : Usize}
    {mine : eval.query.table.IdSet} {news : List (Usize × Usize × eval.query.table.IdSet)}
    (hW : Walked nodes w leads units T heap ps insts gedges j mine news) {c : Nat}
    {st : Usize × Usize × eval.query.table.IdSet} (hst : news[c]? = some st) :
    st.1 = j ∧ ∃ ci I, insts[j.val]? = some ci ∧ InstanceRep nodes heap ci.val I ∧ WalkInst w I ∧
      ∃ J cc ci', insts[st.2.1.val]? = some ci' ∧ InstanceRep nodes heap ci'.val cc ∧
        (cc = J ∨ ∃ dd R F, J = .mk dd R [] ∧ cc = .mk dd F [] ∧ OneClass w F R dd) ∧
        (∃ rsA, ARel w I.path I J.path J rsA) ∧
        ∃ ys, IdSetRep st.2.2 ys ∧ ∀ y ∈ ys, ∃ ρ ks, SwapsOk w ks ρ ∧
          ps[y]? = some (canonOf ks ρ) ∧ ∃ rsA, ARel w I.path I J.path J rsA ∧ ρ ∈ rsA := by
  obtain ⟨ci, I, D, W1, heap1, ps1, chs, h1, h2, h3, h4, h5, h6, -, -, ⟨hra, hrf, hgch, -⟩,
    ⟨T1, -, hcf, -⟩, -, h11⟩ := hW
  obtain ⟨ch, hchc, hso⟩ := h11 c st hst
  obtain ⟨hst1, J0, xs, hJ0, hxs, ⟨T0, ci', e, hT0, hco, hci', -⟩, ys, hys, hyse⟩ := hso
  have hchm : ch ∈ chs := List.mem_of_getElem? hchc
  obtain ⟨⟨rs0, hpar⟩, hsit⟩ := id h3
  have hgc := hgch ch hchm
  obtain ⟨J, rsJ, xs', hJ, hai, hsI, hstep, -, -, -⟩ :=
    childIn_of_gchild E hok hall hu hne hleads hpar hsit h4 hcf.2 hgc (hra ch hchm) (hrf ch hchm)
  have hJJ : J = J0 := Lists.instanceFun (gv_instanceRep_ext h5 hJ) J0 hJ0
  subst hJJ
  obtain ⟨cc, hcc, hrel⟩ := childOut_rel E hT0 hGM hai hsI hstep hco
  have hA : ∃ rsA, ARel w I.path I J.path J rsA := by
    rcases hgc with ⟨J', n, hJ', -, ⟨l', e', happ, hmo, hp⟩, -⟩ |
      ⟨mm, -, J', hJ', ⟨D', m, t, hD', hm, hrr, hel, hfo, jj, hp, -⟩, -⟩
    · have : J' = J := Lists.instanceFun hJ' J hJ
      subst this
      have h := ARel.app (w := w) (ARel.base (p0 := I.path) (i0 := I)) happ hmo hp
      rw [← hp] at h
      exact ⟨_, h⟩
    · have : J' = J := Lists.instanceFun hJ' J hJ
      subst this
      have hp' : J'.path = I.path ++ [.label mm.label, .position jj] := by rw [hp]; simp
      have h := ARel.row (w := w) (ARel.base (p0 := I.path) (i0 := I)) hD' hm hrr hel hfo hp'
      rw [← hp'] at h
      exact ⟨_, h⟩
  have hread : ∀ ρ, Holds ps1 ch.reads ρ → ∃ rsA, ARel w I.path I J.path J rsA ∧ ρ ∈ rsA := by
    intro ρ hρ
    rcases hgc with ⟨J', n, hJ', -, ⟨l', e', happ, hmo, hp⟩, hpl⟩ | ⟨mm, -, J', hJ', -, hrd⟩
    · have : J' = J := Lists.instanceFun hJ' J hJ
      subst this
      obtain ⟨l'', e'', happ', rfl⟩ := (hpl ρ).mp hρ
      rw [happ] at happ'
      cases happ'
      have h := ARel.app (w := w) (ARel.base (p0 := I.path) (i0 := I)) happ hmo hp
      rw [← hp] at h
      exact ⟨_, h, by simp⟩
    · have : J' = J := Lists.instanceFun hJ' J hJ
      subst this
      obtain ⟨D', m, t, hD', hm, hrr, hel, hfo, ⟨jj, hp, -⟩, hB⟩ := hrd ρ hρ
      have hp' : J'.path = I.path ++ [.label mm.label, .position jj] := by rw [hp]; simp
      have h := ARel.row (w := w) (ARel.base (p0 := I.path) (i0 := I)) hD' hm hrr hel hfo hp'
      rw [← hp'] at h
      refine ⟨_, h, ?_⟩
      · rcases hB with hB | rfl | hB
        · exact hB.elim
        · simp
        · simp [hB]
  refine ⟨hst1, ci, I, h1, h2, h3, J, cc, ci', hci', hcc, hrel, hA, ys, hys, fun y hy => ?_⟩
  obtain ⟨x, hx, j', hj', rfl⟩ := (hyse y).mp hy
  obtain ⟨π, ks, hπ, hks, hy', -⟩ := hcf.1 x j' hj'
  have hxs' : x ∈ idsOf ch.reads := by rw [idsOf_eq hxs]; exact hx
  obtain ⟨rsA, hA', hmem⟩ := hread π ⟨x, hxs', hπ⟩
  exact ⟨π, ks, hks, getElem?_of_prefix h6 hy', rsA, hA', hmem⟩

/-- A step of the steps recorded, one list per instance walked. -/
theorem mem_flatten_idx {α : Type} {Ls : List (List α)} {x : α} (h : x ∈ Ls.flatten) :
    ∃ (j c : Nat) (news : List α), Ls[j]? = some news ∧ news[c]? = some x := by
  obtain ⟨news, hn, hx⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hx
  exact ⟨j, c, news, hj, hc⟩

variable (E : Env w A L)
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ [])
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {T : List Key} (hGM : GoodMet w T) {heap : eval.heap.Heap} {ps : List Place}
    {insts : List Usize} {gedges : List (Usize × Usize × Usize)}
    {own : alloc.vec.Vec eval.query.table.IdSet}
    {Ls : List (List (Usize × Usize × eval.query.table.IdSet))}
    (hLs : Ls.length = own.val.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)

include E hok hall hu hne hleads hGM hLs hwk in
/-- **A wanted instance of a finished walk is on the way to a unit** (`down_of_wanted`): an
instance with own places reads a unit from it on (`own_rel`), and a step to a wanted instance is
from one (`walked_step`, `down_of_child`). -/
theorem down_of_tour {w0 : List Bool}
    (hw0 : ∀ (j : Nat) b, w0[j]? = some b →
      ∃ s ys, own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty)
    {j : Nat} (h : Wanted w0 Ls.flatten j) :
    ∀ I, (∃ ci, insts[j]? = some ci ∧ InstanceRep nodes heap ci.val I) → Down w d l I := by
  refine down_of_wanted (fun j I => ∃ ci, insts[j]? = some ci ∧ InstanceRep nodes heap ci.val I)
    ?_ ?_ h
  · rintro j hj I ⟨ci, hci, hI⟩
    obtain ⟨s, ys, hs, hys, hb⟩ := hw0 j true hj
    obtain ⟨y, hy⟩ : ∃ y, y ∈ ys := by
      cases ys with
      | nil => simp at hb
      | cons a _ => exact ⟨a, by simp⟩
    have hjl : j < own.val.length := (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨u, rfl⟩ := exists_index own hjl
    obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ci', I0, D, W1, heap1, ps1, chs, h1, h2, h3, h4, -, -, h7, h8, -⟩ :=
      hwk u s news hs hnews
    obtain ⟨xs, hxs, hxl⟩ := h7
    rw [idSetRep_same hys hxs] at hy
    have hyl := hxl y hy
    have hown : OwnAt w leads units D I0 ps1[y] :=
      (h8 _).mp ⟨y, by rw [idsOf_eq hxs]; exact hy, List.getElem?_eq_getElem hyl⟩
    obtain ⟨⟨rs0, hpar⟩, hsit⟩ := h3
    obtain ⟨f, rsb, hn, hr, -⟩ := own_rel E hok hall hu hne hleads hpar hsit h4 hown
    rw [hci] at h1
    cases h1
    have : I0 = I := Lists.instanceFun h2 I hI
    subst this
    exact ⟨f, rsb, hn, hr⟩
  · rintro st hst I ⟨ci, hci, hI⟩ hD
    obtain ⟨j, c, news, hj, hc⟩ := mem_flatten_idx hst
    have hjl : j < own.val.length := hLs ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨u, rfl⟩ := exists_index own hjl
    obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine :=
      ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨hst1, ci0, I0, h1, h2, -, J, cc, ci', hci', hcc, hrel, ⟨rsA, hA⟩, -⟩ :=
      walked_step E hok hall hu hne hleads hGM (hwk u mine news hmine hj) hc
    have hdown := down_of_child E hA hrel (hD cc ⟨ci', hci', hcc⟩)
    rw [hst1, h1] at hci
    cases hci
    have : I0 = I := Lists.instanceFun h2 I hI
    subst this
    exact hdown

include E hok hall hu hne hleads hLs hwk in
/-- **An own place of an instance of the walk is a global read.** -/
theorem own_place_sound {x i : Nat} {s : eval.query.table.IdSet} {ys : List Nat}
    (hs : own.val[i]? = some s) (hys : IdSetRep s ys) (hx : x ∈ ys) {π : Place}
    (hπ : ps[x]? = some π) : GlobalRead w d l π := by
  have hil : i < own.val.length := (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨u, rfl⟩ := exists_index own hil
  obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ci', I0, D, W1, heap1, ps1, chs, -, -, h3, h4, -, h6, h7, h8, -⟩ :=
    hwk u s news hs hnews
  obtain ⟨xs, hxs, hxl⟩ := h7
  rw [idSetRep_same hys hxs] at hx
  have hxl' := hxl x hx
  have e1 := List.getElem?_eq_getElem hxl'
  have hπ' : ps1[x]? = some π := by
    have e2 := getElem?_of_prefix h6 e1
    rw [hπ] at e2
    cases e2
    exact e1
  have hown : OwnAt w leads units D I0 π :=
    (h8 _).mp ⟨x, by rw [idsOf_eq hxs]; exact hx, hπ'⟩
  exact globalRead_of_own E hok hall hu hne hleads h3 h4 hown

include E hok hall hu hne hleads hGM hLs hwk in
/-- **A place of a step to a wanted instance is a global read**: the canonical place of a place on
a way from a walked instance to a child whose canonical child is on the way to a unit. -/
theorem step_place_sound {w0 : List Bool}
    (hw0 : ∀ (j : Nat) b, w0[j]? = some b →
      ∃ s ys, own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty)
    {st : Usize × Usize × eval.query.table.IdSet} (hst : st ∈ Ls.flatten)
    (hwt : Wanted w0 Ls.flatten st.2.1.val) {ys : List Nat} (hys : IdSetRep st.2.2 ys) {x : Nat}
    (hx : x ∈ ys) {π : Place} (hπ : ps[x]? = some π) : GlobalRead w d l π := by
  obtain ⟨j, c, news, hj, hc⟩ := mem_flatten_idx hst
  have hjl : j < own.val.length := hLs ▸ (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨u, rfl⟩ := exists_index own hjl
  obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine :=
    ⟨_, List.getElem?_eq_getElem hjl⟩
  obtain ⟨-, ci0, I0, -, -, ⟨⟨rs0, hpar⟩, -⟩, J, cc, ci', hci', hcc, hrel, -, ys', hys', hcan⟩ :=
    walked_step E hok hall hu hne hleads hGM (hwk u mine news hmine hj) hc
  rw [idSetRep_same hys hys'] at hx
  obtain ⟨ρ, ks, hks, hy, rsA, hA, hρ⟩ := hcan x hx
  rw [hπ] at hy
  cases hy
  have hdown := down_of_tour E hok hall hu hne hleads hGM hLs hwk hw0 hwt cc ⟨ci', hci', hcc⟩
  exact globalRead_of_step E hpar hA hrel hdown hρ hks

include E hok hall hu hne hleads hGM hLs hwk in
/-- **Soundness of a finished walk**: a `Globals` whose places are the own places of the instances
and the places of the steps to wanted instances, and whose edges are `EdgesOk`, stands only for
global reads. -/
theorem globals_sound {w0 : List Bool}
    (hw0 : ∀ (j : Nat) b, w0[j]? = some b →
      ∃ s ys, own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty)
    {P : List Nat}
    (hP : ∀ x ∈ P, (∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat), own.val[i]? = some s ∧
      IdSetRep s ys ∧ x ∈ ys) ∨
      ∃ st ∈ Ls.flatten, Wanted w0 Ls.flatten st.2.1.val ∧ ∃ ys, IdSetRep st.2.2 ys ∧ x ∈ ys)
    {Es : List (Key × Key × Key)} (hE : EdgesOk w Es) {ρ : Place} (h : GlobalsHold ps P Es ρ) :
    GlobalRead w d l ρ := by
  refine globalsHold_sound E hE (fun x hx π hπ => ?_) h
  rcases hP x hx with ⟨i, s, ys, hs, hys, hx'⟩ | ⟨st, hst, hwt, ys, hys, hx'⟩
  · exact own_place_sound E hok hall hu hne hleads hLs hwk hs hys hx' hπ
  · exact step_place_sound E hok hall hu hne hleads hGM hLs hwk hw0 hst hwt hys hx' hπ

end Walk

end Lemma.Link.QueryWorld
