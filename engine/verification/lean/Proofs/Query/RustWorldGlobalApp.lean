module
public import Proofs.Query.RustWorldGlobalMerge
public import Proofs.Steps.GivenCtxAgree

/-! Part C9d of goal 5: the instances at an application of an instance reached by a walk of
`world.rs` (`app_children`, `AInstanceAt.app`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-- The context of a world of the Rust against the world of the model: it agrees with the program
and the annotations (`CtxAgree`), the program is representable, and `nodes` are its expressions. -/
structure WCtx (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) : Prop where
  agree : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann
  repr : w.ctx.prog.Representable
  nodes : nodes = ctx.program.exprs.nodes.val

/-- **`Ctx::application`** against the evidence of the world. -/
theorem app_lookup {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    (hc : WCtx nodes ctx w) (d n : Usize) :
    eval.context.Ctx.application ctx d n ⦃ r => match r with
      | none => ∀ l x, w.ctx.evidence.application d.val n.val ≠ some (l, x)
      | some (o, e) => ∃ l x, OptNatRep o l ∧ ExprRep nodes e.val x ∧
          w.ctx.evidence.application d.val n.val = some (l, x) ⦄ := by
  have hca := hc.agree
  refine spec_mono (Encode.application_agree ctx d n hca.prog hca.tables hca.shaped hca.wf) ?_
  intro r ⟨hn, hs⟩
  cases r with
  | none => exact hn rfl
  | some p =>
    obtain ⟨o, e⟩ := p
    obtain ⟨l, x, hx, hev, hl⟩ := hs o e rfl
    refine ⟨l, x, ?_, hc.nodes ▸ hx, hev⟩
    cases o with
    | none => simp only [Option.map_none] at hl; subst hl; trivial
    | some u =>
      simp only [Option.map_some] at hl
      subst hl
      refine ⟨rfl, ?_⟩
      obtain ⟨D, hD, r, hr, hrl, _⟩ := (Evidence.ofPlan_application hca.shaped hca.nodup _ _ _ _).mp hev
      exact gvOwner_name hc.repr hD hr hrl

/-- The instances at the application `n` of the instance `I` (`AInstanceAt.app`). -/
def AppOf (w : World) (I : Instance) (n : Nat) (J : Instance) : Prop :=
  ∃ l e, w.ctx.evidence.application I.definition n = some (l, e) ∧
    MayOut w ⟨I.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = I.path ++ [.application n]

/-- States of the instances that `P` holds of: each of an instance cell, every such instance has
one, and each reads places of the table. -/
def Covers (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (P : Instance → Prop) (out : List eval.query.world.Reached) : Prop :=
  ReadsAll ps out ∧ (∀ x ∈ out, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ P J) ∧
    (∀ J, P J → ∃ x ∈ out, InstanceRep nodes heap x.«instance».val J)

theorem covers_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {P : Instance → Prop} {out : List eval.query.world.Reached}
    (he : HeapExtends heap heap') (hp : ps <+: ps') (h : Covers nodes heap ps P out) :
    Covers nodes heap' ps' P out := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨readsAll_mono hp h1, fun x hx => ?_, fun J hJ => ?_⟩
  · obtain ⟨J, hJ, hP⟩ := h2 x hx
    exact ⟨J, gv_instanceRep_ext he hJ, hP⟩
  · obtain ⟨x, hx, hr⟩ := h3 J hJ
    exact ⟨x, hx, gv_instanceRep_ext he hr⟩

/-- The invariant of the loop of `app_children`. -/
def AppLoopInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (js : List Usize) (Js : List Instance) (K : Key) (is : eval.query.table.IdSet) (σ : Place)
    (q : alloc.vec.Vec eval.query.world.Reached × Usize) : Prop :=
  q.2.val ≤ js.length ∧ ReadsAll ps q.1.val ∧
    (∀ x ∈ q.1.val, ∀ ρ, Holds ps x.reads ρ ↔ Holds ps is ρ ∨ ρ = σ) ∧
    (∀ x ∈ q.1.val, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ J ∈ Js ∧ J.path = K) ∧
    (∀ k J, k < q.2.val → Js[k]? = some J → J.path = K →
      ∃ x ∈ q.1.val, InstanceRep nodes heap x.«instance».val J) ∧
    q.1.val.length ≤ q.2.val

/-- **The loop of `app_children`**: a state for every instance of the list at the key `K`, reading
what the state reads and the place of the application. -/
theorem app_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (W : eval.query.world.World) {is : eval.query.table.IdSet}
    (his : ReadsOk ps is) {path : Usize} {K : Key} (hP : PathRep heap path.val K)
    {js : alloc.vec.Vec Usize} {Js : List Instance}
    (hjs : List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) js.val Js)
    {pid : Usize} {σ : Place} (hpid : ps[pid.val]? = some σ) (hroom : ps.length + 3 ≤ Usize.max) :
    eval.query.world.World.app_children_loop W heap is (alloc.vec.Vec.new _) path js pid 0#usize
      ⦃ r => ∃ out : alloc.vec.Vec eval.query.world.Reached, r = tup W out ∧ ReadsAll ps out.val ∧
        (∀ x ∈ out.val, ∀ ρ, Holds ps x.reads ρ ↔ Holds ps is ρ ∨ ρ = σ) ∧
        (∀ x ∈ out.val, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ J ∈ Js ∧ J.path = K) ∧
        (∀ J ∈ Js, J.path = K → ∃ x ∈ out.val, InstanceRep nodes heap x.«instance».val J) ∧
        out.val.length ≤ js.val.length ⦄ := by
  obtain ⟨xs, hxs, hxl⟩ := his
  have hxlen := readsOk_length hxs hxl
  have hmax := alloc.vec.Vec.len_ineq js
  have hpidl : pid.val < ps.length := (List.getElem?_eq_some_iff.mp hpid).1
  unfold eval.query.world.World.app_children_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.world.Reached × Usize =>
      js.val.length + 1 - q.2.val)
    (inv := AppLoopInv nodes heap ps js.val Js K is σ)
  · rintro ⟨out, i⟩ ⟨hi, hrs, hrdx, hin, hcov, hlen⟩
    dsimp only at hi hrs hrdx hin hcov hlen ⊢
    unfold eval.query.world.World.app_children_loop.body
    by_cases hlt : i < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < js.val.length := by simpa using hlt
      obtain ⟨j, J, hj, hJ, hjJ⟩ := forall₂_getElem?_both hjs hlt'
      rw [vec_index_ok hj, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine spec_bind (gv_instance_path hjJ) ?_
      intro c hc
      have hiff : c = path ↔ J.path = K := by
        constructor
        · rintro rfl; exact given_pathRep_functional hc hP
        · intro e; rw [e] at hc; exact UScalar.eq_of_val_eq (given_pathRep_inj hw hc hP)
      have hJm : J ∈ Js := List.mem_of_getElem? hJ
      by_cases hcp : c = path
      · simp only [hcp, ↓reduceIte]
        step with idSet_copy_spec hxs (by omega) as ⟨rd, hrd⟩
        step with idSet_insert_spec hrd pid (by omega) as ⟨prd, hb, hrd1⟩
        obtain ⟨b, rd1⟩ := prd
        obtain ⟨out1, ho1, ho1v⟩ := vpush_ok out ({ «instance» := j, reads := rd1 } :
          eval.query.world.Reached) (by omega)
        refine spec_bind_ok ho1 ?_
        rw [hi2, bind_ok, spec_ok]
        dsimp only [AppLoopInv]
        have hpath := hiff.mp hcp
        refine ⟨⟨by omega, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun k J' hk hJ' hp' => ?_,
          by rw [ho1v]; simp; omega⟩, by omega⟩
        · rw [ho1v] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hrs x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            refine ⟨_, hrd1, fun y hy => ?_⟩
            split at hy
            · exact hxl y hy
            · rcases List.mem_append.mp hy with hy | hy
              · exact hxl y hy
              · simp at hy; omega
        · rw [ho1v] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hrdx x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            intro ρ
            refine holds_insert (fun y => ?_) hpid
            rw [idsOf_eq hrd1, idsOf_eq hxs]
            split
            · rename_i hm
              constructor
              · exact Or.inl
              · rintro (hy | rfl)
                · exact hy
                · exact hm
            · simp
        · rw [ho1v] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hin x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨J, hjJ, hJm, hpath⟩
        · rw [ho1v]
          by_cases hki : k < i.val
          · obtain ⟨x, hx, hr⟩ := hcov k J' hki hJ' hp'
            exact ⟨x, List.mem_append_left _ hx, hr⟩
          · have : k = i.val := by omega
            subst this
            rw [hJ] at hJ'
            cases hJ'
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hjJ⟩
      · simp only [hcp, ↓reduceIte, bind_ok, hi2, spec_ok]
        dsimp only [AppLoopInv]
        refine ⟨⟨show i2.val ≤ js.val.length by omega, hrs, hrdx, hin, fun k J' hk hJ' hp' => ?_,
          show out.val.length ≤ i2.val by omega⟩,
          show js.val.length + 1 - i2.val < js.val.length + 1 - i.val by omega⟩
        change k < i2.val at hk
        by_cases hki : k < i.val
        · exact hcov k J' hki hJ' hp'
        · have : k = i.val := by omega
          subst this
          rw [hJ] at hJ'
          cases hJ'
          exact absurd (hiff.mpr hp') hcp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = js.val.length := by
        have : ¬ i.val < js.val.length := by simpa using hlt
        omega
      refine ⟨out, rfl, hrs, hrdx, hin, fun J hJ hp => ?_, by omega⟩
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hJ
      have hkl : k < js.val.length := by
        rw [hjs.length_eq]; exact (List.getElem?_eq_some_iff.mp hk).1
      exact hcov k J (by omega) hk hp
  · exact ⟨by simp, fun x hx => by simp at hx, fun x hx => by simp at hx, fun x hx => by simp at hx,
      fun k J hk => by simp at hk, by simp⟩

/-- The load after `app_children`. -/
def appF (g : Nat → Nat) (n : Nat) : Nat := recF g (n + 2) + 3

theorem grows_appF {g : Nat → Nat} (hg : Grows g) : Grows (appF g) :=
  ⟨fun a b h => by unfold appF; have := (grows_recF hg).1 (Nat.add_le_add_right h 2); omega,
    fun n => by unfold appF; have := (grows_recF hg).2 (n + 2); omega⟩

/-- What a function of the walk gives: the world keeps what the walk keeps, the load grows by at
most `F`, an `Ok` is what `P` says, and an `Err` names a place `D` says of, which is not
finished. -/
def WalkPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (F : Nat → Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    {α : Type} (P : eval.heap.Heap → List Place → α → Prop) (D : Place → Prop)
    (q : core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ load q.2.1 q.2.2 ps' ≤ F (load W heap ps) ∧
    (∀ r, q.1 = .Ok r → P q.2.2 ps' r) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2 e σ ∧ D σ ∧ Unfin q.2.1 ps' σ) ∧
    (CellsSmall heap → CellsSmall q.2.2)

/-- The size of a world that the loops bound: its load, its roots met and its table `reached`. -/
def wq (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) :
    Nat :=
  load W heap ps + T.length + W.reached.entries.val.length

/-- What a function of the walk that may meet roots gives (`World::global_reads_of`, which calls
`class_root`): as `WalkPost`, but the roots met may grow from `T` to a `T'` of `G`, the table
`reached` may grow, the memo of the global reads may change (`global_reads_of` writes it: of
`KeepsR` only `KeepsA` and `RecKeep` are kept), and the size of the world (`wq`) grows by at most
`F` of it. What an `Ok` gives (`P`) is of the heap, the table and the roots met after the call. -/
def GrowPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (T : List Key) (F : Nat → Nat) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) {α : Type} (P : eval.heap.Heap → List Place → List Key → α → Prop)
    (D : Place → Prop)
    (q : core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  ∃ ps' T', HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ q.2.1.ctx = W.ctx ∧
    (KeepsA W q.2.1 ∧ RecKeep W q.2.1) ∧ ps <+: ps' ∧ T <+: T' ∧ G T' ∧ WorldRep nodes q.2.2 q.2.1 w wid ps' T' ∧
    wq q.2.1 q.2.2 ps' T' ≤ F (wq W heap ps T) + wq W heap ps T ∧
    (∀ r, q.1 = .Ok r → P q.2.2 ps' T' r) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2 e σ ∧ D σ ∧ Unfin q.2.1 ps' σ) ∧
    (CellsSmall heap → CellsSmall q.2.2)

/-- A walk that meets no root gives what one that may meet roots gives. -/
theorem growPost_of_walkPost {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {G : List Key → Prop} {T : List Key} {F : Nat → Nat} (hF : Monotone F)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {α : Type}
    {P : eval.heap.Heap → List Place → α → Prop} {D : Place → Prop}
    {q : core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap}
    (hG : G T) (h : WalkPost nodes w wid T F W heap ps P D q) :
    GrowPost nodes w wid G T F W heap ps (fun heap' ps' _ r => P heap' ps' r) D q := by
  obtain ⟨ps', hS, hl, hok, herr, hsm⟩ := h
  have hlw : load W heap ps ≤ wq W heap ps T := by unfold wq; omega
  have hF' := hF hlw
  refine ⟨ps', T, hS.ext, hS.wf, hS.ctx, ⟨hS.keeps.1, hS.keeps.2.1⟩, hS.pre, List.prefix_refl _,
    hG, hS.rep, ?_, hok, herr, hsm⟩
  unfold wq at hF' ⊢
  rw [hS.reached]
  omega

/-- A place of the table `ps` that is finished in `W`. -/
def PFin (W : eval.query.world.World) (ps : List Place) (ρ : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some ρ ∧ W.finished.val[i]? = some true

/-- Every id of `y` is one of `s` or finished in `W`. -/
def ReadsFrom (W : eval.query.world.World) (s y : eval.query.table.IdSet) : Prop :=
  ∀ x ∈ idsOf y, x ∈ idsOf s ∨ W.finished.val[x]? = some true

theorem pFin_mono {W W' : eval.query.world.World} {ps ps' : List Place}
    (hk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hp : ps <+: ps') {ρ : Place} (h : PFin W ps ρ) : PFin W' ps' ρ := by
  obtain ⟨i, hi, hf⟩ := h
  exact ⟨i, getElem?_of_prefix hp hi, hk i hf⟩

theorem readsFrom_mono {W W' : eval.query.world.World}
    (hk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    {s y : eval.query.table.IdSet} (h : ReadsFrom W s y) : ReadsFrom W' s y :=
  fun x hx => (h x hx).imp id (hk x)

/-- The ids of a set of ids of places of a table with no two equal places, each of whose places is
held by `s` or finished, are of `s` or finished. -/
theorem readsFrom_of_holds {W : eval.query.world.World} {ps : List Place} (hnd : ps.Nodup)
    {s y : eval.query.table.IdSet} (hy : ReadsOk ps y)
    (hH : ∀ ρ, Holds ps y ρ → Holds ps s ρ ∨ PFin W ps ρ) : ReadsFrom W s y := by
  intro x hx
  obtain ⟨xs, hxs, hl⟩ := hy
  have hxl : x < ps.length := hl x (by rw [← idsOf_eq hxs]; exact hx)
  have hρ : ps[x]? = some ps[x] := List.getElem?_eq_getElem hxl
  rcases hH _ ⟨x, hx, hρ⟩ with ⟨i, hi, e⟩ | ⟨i, e, hf⟩
  · have hil : i < ps.length := (List.getElem?_eq_some_iff.mp e).1
    have : i = x := (List.Nodup.getElem?_inj hil hnd).mp (e.trans hρ.symm)
    subst this
    exact Or.inl hi
  · have hil : i < ps.length := (List.getElem?_eq_some_iff.mp e).1
    have : i = x := (List.Nodup.getElem?_inj hil hnd).mp (e.trans hρ.symm)
    subst this
    exact Or.inr hf

theorem pFin_of_finRec {nodes : List ir.program.Node} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {ρ : Place} {a : ARec}
    (h : FinRec nodes W heap ps ρ a) : PFin W ps ρ := by
  obtain ⟨i, r, hi, hf, -⟩ := h
  exact ⟨i, hi, hf⟩

/-- **`World::app_children`**: the instances at the application `n` of the instance of a state,
each reading what the state reads and the place of the application; or the place of the
application, when its record is not known. -/
theorem app_children_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {s : eval.query.world.Reached} {I : Instance}
    (hs : InstanceRep nodes heap s.«instance».val I) (hsr : ReadsOk ps s.reads) {n : Usize}
    (hn : n.val < nameLimit) (hroom : appF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.app_children W heap s n ⦃ q =>
      WalkPost nodes w wid T (appF g) W heap ps
        (fun heap' ps' (out : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (AppOf w I n.val) out.val ∧
            out.val.length ≤ heap'.cells.val.length ∧
            ∀ x ∈ out.val, ∀ ρ, Holds ps' x.reads ρ ↔ Holds ps' s.reads ρ ∨
              ∃ l e, w.ctx.evidence.application I.definition n.val = some (l, e) ∧
                ρ = ⟨I.frameOf l, e⟩)
        (fun σ => ∃ l e, w.ctx.evidence.application I.definition n.val = some (l, e) ∧
          σ = ⟨I.frameOf l, e⟩) q ∧
      (∀ r, q.1 = .Ok r → ∀ y ∈ r.val, ReadsFrom q.2.1 s.reads y.reads) ⦄ := by
  have hL0 : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  have hR := (grows_recF hg).2 (load W heap ps + 2)
  unfold appF at hroom
  unfold eval.query.world.World.app_children
  step with gv_instance_definition hs as ⟨d, hd⟩
  refine spec_bind (app_lookup hc d n) ?_
  intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    rw [spec_ok]
    refine ⟨?_, fun r hr y hy => by
      injection hr with hr; subst hr; simp [alloc.vec.Vec.new] at hy⟩
    unfold WalkPost
    dsimp only
    refine ⟨ps, Stp.refl hw h, (grows_appF hg).2 _, fun r hr => ?_, fun e he => (by cases he), id⟩
    injection hr with hr
    subst hr
    refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
      fun x hx => by simp at hx⟩
    obtain ⟨l, e, he, -⟩ := hJ
    rw [hd.1] at ho
    exact absurd he (ho l e)
  | some p =>
    obtain ⟨owner, e⟩ := p
    obtain ⟨l, x, hol, hx, hev⟩ := ho
    rw [hd.1] at hev
    obtain ⟨frame, heap1, hfr, hst1, hfrr⟩ := make_frame_step hwe hw (by omega) hs hol
    have hsm1 := make_frame_small hwe hw (by omega) hs hol hfr
    refine spec_bind_ok hfr ?_
    obtain ⟨hS1, hl1⟩ := Stp.heap h hst1
    have hp : PlaceRep nodes heap1 { frame := frame, expr := e } ⟨I.frameOf l, x⟩ :=
      ⟨hfrr, hx⟩
    have hr1 : recF g (load W heap1 ps) + 2 ≤ Usize.max := by
      have := (grows_recF hg).1 hl1; omega
    step with rep_walk E hg hK hwe hst1.2.1 hS1.rep hp hr1 as
      ⟨r, W2, heap2, ps2, hS2, hmem2, hl2, hok, herr, hsm2⟩
    have hl2' : load W2 heap2 ps2 ≤ recF g (load W heap ps + 2) :=
      hl2.trans ((grows_recF hg).1 hl1)
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨?_, fun r hr => by cases hr⟩
      unfold WalkPost
      dsimp only
      obtain ⟨rfl, hu⟩ := herr _ rfl
      refine ⟨ps2, hS1.trans hS2, ?_, ?_, ?_, fun h => hsm2 (hsm1 h)⟩
      · unfold appF; omega
      · intro r hr; cases hr
      intro e' he'
      injection he' with he'
      subst he'
      exact ⟨_, gv_placeRep_ext hS2.ext hp, ⟨l, x, hev, rfl⟩, hu⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, har, hfin⟩ := hok val rfl
      have hs2 := gv_instanceRep_ext (heapExtends_trans hst1.1 hS2.ext) hs
      step with gv_instance_path hs2 as ⟨base, hbase⟩
      have hL2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
      obtain ⟨path, heap3, hpush, hst3, hpath⟩ := path_push_step (s := .Application n)
        (g := .application n.val) hwe hS2.wf (by omega) hbase ⟨rfl, hn⟩
      have hsm3 := path_push_small hS2.wf (by omega) hbase hpush
      rw [hpush, bind_ok]
      obtain ⟨hS3, hl3⟩ := Stp.heap hS2.rep hst3
      have hra3 := repRep_mono hst3.1 hra
      step with insts_of_spec hra3 as ⟨js, hjs, hjsl⟩
      have hp3 := gv_placeRep_ext (heapExtends_trans hS2.ext hst3.1) hp
      have hL3 : heap3.cells.val.length + ps2.length ≤ load W2 heap3 ps2 := by unfold load; omega
      step with id_walk hwe hst3.2.1 hS3.rep hp3 (by omega) as ⟨pid, W4, ps4, hS4, hpid, hps4, hl4⟩
      have hsr4 : ReadsOk ps4 s.reads := readsOk_mono (hS2.pre.trans hS4.pre) hsr
      have hL4 : heap3.cells.val.length + ps4.length ≤ load W4 heap3 ps4 := by unfold load; omega
      refine spec_bind (app_loop_spec hst3.2.1 W4 hsr4 hpath hjs hpid (by omega)) ?_
      rintro _ ⟨out, rfl, hrs, hrd, hin, hcov, hlen⟩
      show (ok (core.result.Result.Ok out, W4, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨?_, fun r hr y hy => ?_⟩
      rotate_left
      · injection hr with hr
        subst hr
        refine readsFrom_of_holds hS4.rep.table.2.1 (hrs y hy) fun ρ hρ => ?_
        rcases (hrd y hy ρ).mp hρ with h | rfl
        · exact Or.inl h
        · exact Or.inr (pFin_mono (fun i h => hS4.keeps.1.1.1 i (hS3.keeps.1.1.1 i h))
            (hS3.pre.trans hS4.pre) (pFin_of_finRec hfin))
      unfold WalkPost
      dsimp only
      refine ⟨ps4, (hS1.trans hS2).trans (hS3.trans hS4), ?_, ?_, ?_,
        fun h => hsm3 (hsm2 (hsm1 h))⟩
      · unfold appF; omega
      rotate_left
      · intro e he; cases he
      intro r hr
      injection hr with hr
      subst hr
      refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => ?_⟩, hlen.trans hjsl, fun y hy ρ => ?_⟩
      · obtain ⟨J, hJ, hJm, hJp⟩ := hin y hy
        refine ⟨J, hJ, l, x, hev, (har.insts J).mpr hJm, ?_⟩
        rw [hJp]
      · obtain ⟨l', e', he', hm', hp'⟩ := hJ
        rw [he'] at hev
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        exact hcov J ((har.insts J).mp hm') hp'
      · rw [hrd y hy ρ]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨l, x, hev, rfl⟩
        · rintro (h | ⟨l', e', he', rfl⟩)
          · exact Or.inl h
          · rw [hev] at he'
            simp only [Option.some.injEq, Prod.mk.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            exact Or.inr rfl

end Lemma.Link.QueryWorld
