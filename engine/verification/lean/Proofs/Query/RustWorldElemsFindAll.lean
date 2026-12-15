module
public import Proofs.Query.RustWorldElemsFound

/-! Part C9c of goal 5, run 2: **`find_elements`** (`world.rs`; `ElemFromE.found`) against `foundSrc`
(QueryRecord.lean): at `find l c`, the set of the list place, then `found_elements` over each of its
lists. The places it finishes: the list place and `condFin` of each list (`findFin`).

The elements of a list are cells that its cell holds, so at most `kidsSum` of the heap, so at most
the load (`valEls_length_le_kids`); the lists are distinct cells, so at most the cells
(`listsOf_length_le`). The bound is two turns of `condStep` per element of each list. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## The elements of a list are cells it holds -/

/-- **The elements of a value are at most the cells the cells of the heap hold.** -/
theorem valEls_length_le_kids {heap : eval.heap.Heap} {i : Nat} {x : Value}
    (hx : ValueRep nodes heap i x) : (valEls x).length ≤ kidsSum heap heap.cells.val.length := by
  cases hx
  case list s ts hs ht h =>
    have hi : i < heap.cells.val.length := (List.getElem?_eq_some_iff.mp h).1
    have hk := kidsAt_le heap hi
    rw [kidsAt_of h] at hk
    simp only [valEls, Value.asList?, Option.getD_some]
    rw [← ht.length_eq]
    simpa [cellKids, cellParts] using hk
  case keyed s v rl hs hv hr h =>
    have hi : i < heap.cells.val.length := (List.getElem?_eq_some_iff.mp h).1
    have hk := kidsAt_le heap hi
    rw [kidsAt_of h] at hk
    have hl := Lists.rowsRep_length _ rl hr
    simp only [cellKids, cellParts, List.length_append, List.length_map] at hk
    simp only [valEls, Value.asList?, Option.getD_some, List.length_map]
    omega
  all_goals simp [valEls, Value.asList?]

theorem forall₂_right_ex {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨a, ha, hr⟩ := ih z hz
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## Over the lists -/

/-- The places that `found_elements` finishes over the lists `vs`. -/
def findFinL (R : Place → ARec) (π : Place) (c : Expr) (vs : List Value) : List Place :=
  vs.flatMap fun v => condFin R π c (valEls v)

/-- The places whose records `found_elements` adds over the lists `vs`. -/
def findSrcL (R : Place → ARec) (π : Place) (c : Expr) (vs : List Value) : List Place :=
  vs.flatMap fun v => foundIn R π c (valEls v)

theorem foundIn_sub {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {σ : Place}
    (h : σ ∈ foundIn R π c ts) : σ ∈ condFin R π c ts := by
  rw [foundIn_of (R1 := R) (fun _ _ => rfl)] at h
  rw [condFin_eq]
  exact foundUpTo_sub (le_refl _) h

theorem findSrcL_sub {R : Place → ARec} {π : Place} {c : Expr} {vs : List Value} {σ : Place}
    (h : σ ∈ findSrcL R π c vs) : σ ∈ findFinL R π c vs := by
  obtain ⟨v, hv, hσ⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v, hv, foundIn_sub hσ⟩

theorem findL_congr {R1 R2 : Place → ARec} {π : Place} {c : Expr} {vs : List Value}
    (h : ∀ σ ∈ findFinL R1 π c vs, R2 σ = R1 σ) :
    findFinL R2 π c vs = findFinL R1 π c vs ∧ findSrcL R2 π c vs = findSrcL R1 π c vs := by
  have hv : ∀ v ∈ vs, ∀ σ ∈ condFin R1 π c (valEls v), R2 σ = R1 σ :=
    fun v hv σ hσ => h σ (List.mem_flatMap.mpr ⟨v, hv, hσ⟩)
  refine ⟨List.flatMap_congr fun v hm => condFin_congr (hv v hm),
    List.flatMap_congr fun v hm => foundIn_congr (hv v hm)⟩

theorem findL_take_succ (R : Place → ARec) (π : Place) (c : Expr) {vs : List Value} {k : Nat}
    (hk : k < vs.length) :
    findFinL R π c (vs.take (k + 1)) = findFinL R π c (vs.take k) ++ condFin R π c (valEls vs[k]) ∧
    findSrcL R π c (vs.take (k + 1)) = findSrcL R π c (vs.take k) ++ foundIn R π c (valEls vs[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [findFinL, findSrcL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact ⟨trivial, trivial⟩

theorem findFinL_take_sub {R : Place → ARec} {π : Place} {c : Expr} {vs : List Value} {k : Nat}
    {σ : Place} (h : σ ∈ findFinL R π c (vs.take k)) : σ ∈ findFinL R π c vs := by
  obtain ⟨v, hv, hσ⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v, List.mem_of_mem_take hv, hσ⟩

/-! ## The loop of `find_elements` -/

/-- The fixed data of the loop of `find_elements`: from the world `W1` after the list place `lp`
was recalled with the record `a`, whose lists are `vs`, at the place `π` of `find` with the
condition `c`. -/
structure FindCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  lp : Place
  a : ARec
  π : Place
  c : Expr
  vs : List Value
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `find_elements` after `k` lists. -/
def FindInvP (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : FindCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.vs.length ∧
    load Wk hk ps ≤ (condStep g)^[2 * c.B1 * k] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    (∀ σ ∈ findFinL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
      ∃ b, FinRec nodes Wk hk ps σ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
        t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k),
        σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `find_elements`. -/
def FindPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : FindCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (condStep g)^[2 * c.B1 * c.vs.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2.1) ∧ FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    (q.1 = .Ok () →
      (∀ σ ∈ findFinL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
        ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ findSrcL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ findSrcL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ findFinL (recOf nodes q.2.1 q.2.2.1 ps') c.π c.c c.vs)

/-- The post of a turn of the loop of `find_elements` from `k` lists. -/
def FindTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : FindCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => FindPost nodes w wid g c y
  | .cont x' => (∃ ps, FindInvP nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.vs.length - x'.2.2.2.val < c.vs.length - k

/-- The Rust lists of the list place stand for `c.vs`, each list-like, each of at most `c.B1` and
`2 ^ 30` elements. -/
structure FindIn (nodes : List ir.program.Node) (c : FindCtx) (ls : alloc.vec.Vec Usize) : Prop where
  ls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs
  like : ∀ v ∈ c.vs, v.IsListLike
  len : ∀ v ∈ c.vs, (valEls v).length ≤ c.B1
  small : ∀ v ∈ c.vs, (valEls v).length ≤ 2 ^ 30

/-- A turn of the loop of `find_elements`. -/
theorem find_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : FindCtx} {ls : alloc.vec.Vec Usize} (hin : FindIn nodes c ls)
    {pi : eval.outcome.Place} (hp : PlaceRep nodes c.heap1 pi c.π) {cond : Usize}
    (hcc : ExprRep nodes cond.val c.c)
    (hroom : 2 * (condStep g)^[2 * c.B1 * c.vs.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : FindInvP nodes w wid g c ps Wk hk ek k.val) :
    eval.query.world.World.find_elements_loop.body pi.frame pi.expr cond ls Wk hk ek k ⦃
      FindTurn nodes w wid g c k.val ⦄ := by
  have hlen : ls.val.length = c.vs.length := hin.ls.length_eq
  obtain ⟨hSk, hkv, hlk, hcsk, hFa, hFin, hEk, hFk⟩ := h
  have hGs := grows_condStep hg
  unfold eval.query.world.World.find_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.vs.length := by scalar_tac
    have hil : k.val < ls.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have hx1 : ValueRep nodes c.heap1 i1.val c.vs[k.val] := by
      have := (List.forall₂_iff_get.mp hin.ls).2 k.val hil hkl
      simpa [← hi1] using this
    have hxk : ValueRep nodes hk i1.val c.vs[k.val] := heapExtends_value hSk.1.ext hx1
    obtain ⟨ts, hts⟩ := hin.like _ (List.getElem_mem hkl)
    have hve : valEls c.vs[k.val] = ts := by simp [valEls, hts]
    have htl : ts.length ≤ c.B1 := hve ▸ hin.len _ (List.getElem_mem hkl)
    have hts2 : ts.length ≤ 2 ^ 30 := hve ▸ hin.small _ (List.getElem_mem hkl)
    set Bk := (condStep g)^[2 * c.B1 * k.val] c.B1 with hBk
    have hBk1 : (condStep g)^[2 * ts.length] Bk ≤ (condStep g)^[2 * c.B1 * (k.val + 1)] c.B1 := by
      rw [hBk, ← Function.iterate_add_apply]
      exact iterate_le_iterate hGs (by rw [Nat.mul_succ]; omega) _
    have hBn : (condStep g)^[2 * c.B1 * (k.val + 1)] c.B1 ≤
        (condStep g)^[2 * c.B1 * c.vs.length] c.B1 :=
      iterate_le_iterate hGs (Nat.mul_le_mul_left _ hkl) _
    have hB1 : c.B1 ≤ Bk := le_iterate hGs _ _
    have hrk := hSk.1.rep
    have hwk := hSk.1.wf
    have hpk : PlaceRep nodes hk { frame := pi.frame, expr := pi.expr } c.π :=
      heapExtends_place hSk.1.ext hp
    refine spec_bind (found_elements_R hR hg hwe hwk hrk hpk hxk hts hcc hlk (by omega) hts2 hEk
      hFk (by omega)) ?_
    rintro ⟨r, W2, h2, el2⟩ ⟨ps2, hS2, hl2, hcs2, hok2, herr2⟩
    dsimp only at hS2 hl2 hcs2 hok2 herr2
    simp only [Std.uncurry_apply_pair]
    set R2 := recOf nodes W2 h2 ps2
    obtain ⟨hFin2, hrec2⟩ := fin_stable hrk hS2
      (L := fun σ => σ ∈ findFinL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k.val)) hFin
    obtain ⟨hcF, hcS⟩ := findL_congr (vs := c.vs.take k.val) hrec2
    have hFa2 : FinRec nodes W2 h2 ps2 c.lp c.a :=
      (recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hrk.table.2.1 hS2.1.rep.table.2.1 hFa).1
    have hS02 := hSk.trans hS2
    have hcs02 : CellsSmall c.heap1 → CellsSmall h2 := fun x => hcs2 (hcsk x)
    obtain ⟨hTF, hTS⟩ := findL_take_succ R2 c.π c.c hkl
    rw [hve] at hTF hTS
    cases r with
    | Err e =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      obtain ⟨σ, hpσ, hu, hm⟩ := herr2 e rfl
      refine ⟨ps2, hS02, (hl2.trans hBk1).trans hBn, hcs02, hFa2, fun hq => by simp at hq,
        fun e' he' => ?_⟩
      have he : e = e' := by simpa using he'
      subst he
      refine ⟨σ, hpσ, hu, findFinL_take_sub (k := k.val + 1) ?_⟩
      rw [hTF]
      exact List.mem_append_right _ hm
    | Ok u =>
      obtain ⟨hFk2, hE2, hF2⟩ := hok2 rfl
      rw [branch_ok', bind_ok]
      dsimp only
      step as ⟨k', hk'⟩
      have hsrc : ∀ (Q : ARec → Prop), (∃ ρ ∈ findSrcL R2 c.π c.c (c.vs.take (k.val + 1)),
          Q (R2 ρ)) ↔ (∃ ρ ∈ findSrcL (recOf nodes Wk hk ps) c.π c.c (c.vs.take k.val),
            Q (recOf nodes Wk hk ps ρ)) ∨ ∃ ρ ∈ foundIn R2 c.π c.c ts, Q (R2 ρ) := by
        intro Q
        rw [hTS]
        constructor
        · rintro ⟨ρ, hm, hq⟩
          rcases List.mem_append.mp hm with hm | hm
          · rw [hcS] at hm
            refine Or.inl ⟨ρ, hm, ?_⟩
            rw [← hrec2 ρ (findSrcL_sub hm)]
            exact hq
          · exact Or.inr ⟨ρ, hm, hq⟩
        · rintro (⟨ρ, hm, hq⟩ | ⟨ρ, hm, hq⟩)
          · refine ⟨ρ, List.mem_append_left _ (by rw [hcS]; exact hm), ?_⟩
            rw [show R2 ρ = recOf nodes Wk hk ps ρ from hrec2 ρ (findSrcL_sub hm)]
            exact hq
          · exact ⟨ρ, List.mem_append_right _ hm, hq⟩
      refine ⟨⟨ps2, hS02, by rw [hk']; omega, by rw [hk']; exact hl2.trans hBk1, hcs02, hFa2,
        ?_, ?_, ?_⟩, by
        show c.vs.length - k'.val < c.vs.length - k.val
        omega⟩
      · rw [hk']
        intro σ hσ
        rw [hTF, hcF] at hσ
        rcases List.mem_append.mp hσ with hσ | hσ
        · exact hFin2 σ hσ
        · exact hFk2 σ hσ
      · rw [hk']
        refine thunksOf_iff hE2 fun t => ?_
        rw [hsrc (fun x => t ∈ x.elems)]
        exact or_assoc
      · rw [hk']
        refine placesOf_iff hF2 fun σ => ?_
        rw [hsrc (fun x => σ ∈ x.families)]
        exact or_assoc
  · simp only [spec_ok]
    have hke : k.val = c.vs.length := by scalar_tac
    rw [hke, List.take_length] at hFin hEk hFk
    rw [hke] at hlk
    exact ⟨ps, hSk, hlk, hcsk, hFa, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `find_elements`**. -/
theorem find_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : FindCtx} {ls : alloc.vec.Vec Usize} (hin : FindIn nodes c ls)
    {pi : eval.outcome.Place} (hp : PlaceRep nodes c.heap1 pi c.π) {cond : Usize}
    (hcc : ExprRep nodes cond.val c.c)
    (hroom : 2 * (condStep g)^[2 * c.B1 * c.vs.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, FindInvP nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.find_elements_loop.body pi.frame pi.expr cond ls s1 h1 e1 k1) x ⦃
      FindPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.vs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, FindInvP nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (find_body_spec hR hg hwe hin hp hcc hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `find_elements` -/

/-- The list and the condition of `find`. -/
def findKind : Expr → Option (Expr × Expr)
  | .find l c => some (l, c)
  | _ => none

/-- The list and the condition node of `Find`. -/
def findNode : ir.program.Node → Option (Usize × Usize)
  | .Find l c => some (l, c)
  | _ => none

/-- The places that `find_elements` at `π` finishes: the list place and `condFin` of each of its
lists. On `Err`, the place it gives is one of them. -/
noncomputable def findFin (R : Place → ARec) (π : Place) : List Place :=
  match findKind π.expr with
  | some (l, c) => ⟨π.frame, l⟩ :: findFinL R π c (listsOf (R ⟨π.frame, l⟩).rep)
  | none => []

theorem foundSrc_of_kind {R : Place → ARec} {π : Place} {l c : Expr}
    (h : findKind π.expr = some (l, c)) :
    foundSrc R π = findSrcL R π c (listsOf (R ⟨π.frame, l⟩).rep) := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [findKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem foundSrc_of_none {R : Place → ARec} {π : Place} (h : findKind π.expr = none) :
    foundSrc R π = [] := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp_all [findKind, foundSrc]

theorem findNode_of_expr {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧ ((findKind x = none ∧ findNode n = none) ∨
      ∃ l c ul uc, findKind x = some (l, c) ∧ findNode n = some (ul, uc) ∧
        ExprRep nodes ul.val l ∧ ExprRep nodes uc.val c) := by
  cases hx <;>
    first
    | exact ⟨_, by assumption, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨_, by assumption, Or.inr ⟨_, _, _, _, rfl, rfl, ‹_›, ‹_›⟩⟩

/-- The rest of `find_elements` once the node is known. -/
def findCore (self : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (el : eval.query.world.Elems) (l c : Usize) :
    Result ((core.result.Result Unit eval.outcome.Place) ×
      eval.query.world.World × eval.heap.Heap × eval.query.world.Elems) := do
  let (r, self1, heap1) ← eval.query.world.World.rep self heap { pi with expr := l }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ls ← eval.query.world.lists_of val
    eval.query.world.World.find_elements_loop self1 heap1 pi.frame pi.expr el c ls 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, self1, heap1, el)

theorem find_elements_none {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {el : eval.query.world.Elems} {n : ir.program.Node}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n) (hb : findNode n = none) :
    eval.query.world.World.find_elements self heap pi el =
      ok (core.result.Result.Ok (), self, heap, el) := by
  unfold eval.query.world.World.find_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp_all [findNode]

theorem find_elements_some {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {el : eval.query.world.Elems} {n : ir.program.Node} {l c : Usize}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : findNode n = some (l, c)) :
    eval.query.world.World.find_elements self heap pi el = findCore self heap pi el l c := by
  unfold eval.query.world.World.find_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [findNode, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rfl

/-- The bound of `find_elements` from the load `n`: the set of the list place, then two turns of
`condStep` per element of each list (at most `recF g n` lists, each of at most `recF g n`
elements). -/
def findF (g : Nat → Nat) (n : Nat) : Nat :=
  (condStep g)^[2 * recF g n * recF g n] (recF g n)

theorem grows_findF {g : Nat → Nat} (hg : Grows g) : Grows (findF g) := by
  have hS := grows_condStep hg
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold findF
    have h1 := hR.1 hab
    exact (iterate_mono hS _ h1).trans
      (iterate_le_iterate hS (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h1) _)
  · exact (hR.2 n).trans (le_iterate hS _ _)

/-- **`find_elements`** (`ElemFromE.found`): at `find l c`, the elements and families of the
records of `foundSrc` added, the list place and `condFin` of each of its lists finished
(`findFin`); on `Err`, one of these, not finished. `CellsSmall` of the heap bounds the elements of a
list by `2 ^ 30` (their positions are `NatRep`s); the room is the only other premise beyond the
state. -/
theorem find_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * findF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.find_elements W heap p el ⦃ ElemsPost nodes w wid T W heap ps
      (findF g (load W heap ps)) (fun R => findFin R π) (fun R => foundSrc R π) E0 F0
      (fun R σ => σ ∈ findFin R π) ⦄ := by
  obtain ⟨n, hn, hcase⟩ := findNode_of_expr hp.2
  have hRf := grows_recF hg
  have hGs := grows_condStep hg
  set B1 := recF g (load W heap ps) with hB1
  have hre : B1 ≤ findF g (load W heap ps) := le_iterate hGs _ _
  rcases hcase with ⟨hk, hb⟩ | ⟨l, c, ul, uc, hk, hb, hul, huc⟩
  · rw [find_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨ps, StpR.refl hw h, (grows_findF hg).2 _, id, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩
    · simp [findFin, hk]
    · exact thunksOf_iff hE fun t => by simp [foundSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [foundSrc_of_none hk]
  · rw [find_elements_some (hN ▸ hn) hb]
    unfold findCore
    have hp1 : PlaceRep nodes heap { p with expr := ul } ⟨π.frame, l⟩ := ⟨hp.1, hul⟩
    step with rep_F hR hw h hp1 (by omega)
      as ⟨r, W1, heap1, ps1, hS1, hm1, hl1, hok1, herr1, hfo1, hcs1⟩
    have hfin_l : ∀ R : Place → ARec, ⟨π.frame, l⟩ ∈ findFin R π := fun R => by
      simp [findFin, hk]
    cases r with
    | Err e =>
      obtain ⟨rfl, hu⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hre, hcs1, fun hc => by simp at hc, fun e he => ?_⟩
      have he' : { p with expr := ul } = e := by simpa using he
      subst he'
      exact ⟨⟨π.frame, l⟩, heapExtends_place hS1.1.ext hp1, hu, hfin_l _⟩
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      rw [world_lists_of_eq]
      step with QueryLists.lists_of_spec hra as ⟨ls, hls⟩
      rw [← listsOf_eq_repLists] at hls
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hcs1' : CellsSmall heap1 := hcs1 hcs
      have hAR : ARec.Rep w ⟨π.frame, l⟩ a := by
        obtain ⟨i, r1, hi, hf, -, -⟩ := id hFa
        have h2 := finRec_of hr1 hi hf
        rw [recOf_eq hr1.table.2.1 hFa] at h2
        exact h2.2
      have hLL : ∀ v ∈ listsOf a.rep, v.IsListLike := fun v hv => by
        apply hAR.listsLike v
        cases hA : a.rep <;> simp_all [listsOf, ARep.parts]
      have hload1 : heap1.cells.val.length + kidsSum heap1 heap1.cells.val.length ≤ B1 := by
        have : heap1.cells.val.length + kidsSum heap1 heap1.cells.val.length ≤
            load W1 heap1 ps1 := by unfold load; omega
        omega
      have hlen : (listsOf a.rep).length ≤ B1 := by
        have := listsOf_length_le hra
        omega
      have hlsv : ∀ v ∈ listsOf a.rep, ∃ i, ValueRep nodes heap1 i v := fun v hv => by
        obtain ⟨i, -, hx⟩ := forall₂_right_ex hls v hv
        exact ⟨i.val, hx⟩
      have hin : FindIn nodes ⟨T, W1, heap1, ps1, B1, ⟨π.frame, l⟩, a, π, c, listsOf a.rep, E0, F0⟩
          ls := ⟨hls, hLL, fun v hv => by
            obtain ⟨i, hx⟩ := hlsv v hv
            have := valEls_length_le_kids hx
            dsimp only; omega,
          fun v hv => by
            obtain ⟨i, hx⟩ := hlsv v hv
            exact valEls_length_le hcs1' hx⟩
      have hit : (condStep g)^[2 * B1 * (listsOf a.rep).length] B1 ≤ findF g (load W heap ps) :=
        iterate_le_iterate hGs (Nat.mul_le_mul_left _ hlen) _
      unfold eval.query.world.World.find_elements_loop
      refine spec_mono (find_loop_spec (c := ⟨T, W1, heap1, ps1, B1, ⟨π.frame, l⟩, a, π, c,
        listsOf a.rep, E0, F0⟩) hR hg hwe hin (heapExtends_place hS1.1.ext hp) huc
        (by dsimp only; omega)
        (W1, heap1, el, 0#usize) ⟨ps1, StpR.refl hw1 hr1, Nat.zero_le _, by simpa using hl1, id,
          hFa, by simp [findFinL], ?_, ?_⟩) ?_
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [findSrcL]
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [findSrcL]
      · rintro q ⟨ps', hS, hlq, hcsq, hFaq, hokq, herrq⟩
        have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ = a := recOf_eq hS.1.rep.table.2.1 hFaq
        have hfin : findFin (recOf nodes q.2.1 q.2.2.1 ps') π = ⟨π.frame, l⟩ ::
            findFinL (recOf nodes q.2.1 q.2.2.1 ps') π c (listsOf a.rep) := by
          simp only [findFin, hk]
          rw [hRa]
        have hsrc : foundSrc (recOf nodes q.2.1 q.2.2.1 ps') π =
            findSrcL (recOf nodes q.2.1 q.2.2.1 ps') π c (listsOf a.rep) := by
          rw [foundSrc_of_kind hk, hRa]
        refine ⟨ps', hS1.trans hS, hlq.trans hit, fun x => hcsq (hcs1 x), fun hq1 => ?_,
          fun e he => ?_⟩
        · obtain ⟨hFin, hE', hF'⟩ := hokq hq1
          beta_reduce
          rw [hfin, hsrc]
          refine ⟨fun σ hσ => ?_, hE', hF'⟩
          rcases List.mem_cons.mp hσ with rfl | hσ
          · exact ⟨a, hFaq⟩
          · exact hFin σ hσ
        · obtain ⟨σ, hpσ, hu, hm⟩ := herrq e he
          refine ⟨σ, hpσ, hu, ?_⟩
          beta_reduce
          rw [hfin]
          exact List.mem_cons_of_mem _ hm

end Lemma.Link.QueryWorld
