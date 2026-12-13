module

public import Proofs.Query.RustLists2Elem

/-! Part C8 of goal 5, run 5: **the loop of `keys_of_list`** over the elements of one list
(`keys_of_list_loop0`), which stops at the first `Err` and once `run.every` is false.

- `KR.elems`: `element_keys` over elements, in order, from the empty run.
- `elemGrow`: the cells `element_keys` makes at most for an element.
- `ElemErr`: the error of an element: its place not given, or the error of a choice of an instance
  value of it.
- `elems_loop_spec`: the loop. With no error it has processed a prefix `ts.take k`, all of `ts` or
  up to the first element after which `every` is false; with an error at element `i`, every
  element before `i` was processed and left `every` true. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists

/-- The empty `KeyRun`. -/
def KR.empty : KR := ⟨[], false, false, true, [], []⟩

/-- `element_keys` over elements, in order. -/
def KR.elems (P : Program) (R : Place → ARep) (S : KR) (ts : List Thunk) : KR :=
  ts.foldl (KR.elem P R) S

/-- The cells that `element_keys` makes at most for an element. -/
def elemGrow (P : Program) (R : Place → ARep) (t : Thunk) : Nat :=
  2 + ((elemVals R t).map (keyGrow P)).sum

/-- The places that `element_keys` adds to the reads at most for an element. -/
def elemReads (P : Program) (R : Place → ARep) (t : Thunk) : Nat :=
  1 + ((elemVals R t).map (keyGrow P)).sum

/-- **The error of an element**: its place not given, or (its place given) the error of a choice
of one of its instance values. -/
def ElemErr (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (P : Program) (t : Thunk) (q : eval.outcome.Place) : Prop :=
  (∃ ρ ∈ t.reads, PlaceRep nodes heap q ρ ∧ ρ ∉ gv) ∨
    ((∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∃ u ∈ elemVals (fun p => (R p).rep) t, ChoiceErr nodes heap gv R P u q)

/-- What `element_keys` looked up for an element is given. -/
def ElemLooked (gv : List Place) (R : Place → ARec) (P : Program) (t : Thunk) : Prop :=
  (∀ ρ ∈ t.reads, ρ ∈ gv) ∧
    ∀ u ∈ elemVals (fun p => (R p).rep) t, ∀ j ps, u = .inst j → keyPlaces P j = some ps →
      KeysLooked gv R ps

theorem elemErr_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {gv : List Place} {R : Place → ARec} {P : Program} {t : Thunk}
    {q : eval.outcome.Place} (h : ElemErr nodes heap gv R P t q) : ElemErr nodes heap' gv R P t q := by
  rcases h with ⟨ρ, hρ, hq, hn⟩ | ⟨hg, u, hu, hce⟩
  · exact Or.inl ⟨ρ, hρ, placeRep_mono (nodesMono_refl _) hx hq, hn⟩
  · exact Or.inr ⟨hg, u, hu, choiceErr_mono hx hce⟩

theorem elem_len (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).reads.length ≤ S.reads.length + elemReads P R t ∧
    (S.elem P R t).pool.length ≤ S.pool.length + (elemVals R t).length ∧
    (S.elem P R t).starts = S.starts ++ [S.pool.length] := by
  cases t with
  | ready u =>
    obtain ⟨h1, h2, -, h4, -⟩ := addAll_len P R [u] { S with starts := S.starts ++ [S.pool.length] }
    simp only [KR.elem, elemReads, elemVals]
    refine ⟨?_, ?_, h4⟩
    · simp only at h1; omega
    · simp only at h2; omega
  | pending e Ψ =>
    obtain ⟨h1, h2, -, h4, -⟩ := addAll_len P R ((R ⟨Ψ, e⟩).parts.insts.map Value.inst)
      { S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] }
    simp only [KR.elem, elemReads, elemVals]
    refine ⟨?_, ?_, h4⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
    · simp only at h2; omega

theorem elems_snoc (P : Program) (R : Place → ARep) (S : KR) (ts : List Thunk) (t : Thunk) :
    S.elems P R (ts ++ [t]) = (S.elems P R ts).elem P R t := by
  simp [KR.elems, List.foldl_append]

theorem elems_len (P : Program) (R : Place → ARep) :
    ∀ (ts : List Thunk),
      (KR.empty.elems P R ts).reads.length ≤ (ts.map (elemReads P R)).sum ∧
      (KR.empty.elems P R ts).pool.length ≤ (ts.map fun t => (elemVals R t).length).sum ∧
      (KR.empty.elems P R ts).starts.length = ts.length := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => simp [KR.elems, KR.empty]
  | append_singleton ts t ih =>
    rw [elems_snoc]
    obtain ⟨h1, h2, h3⟩ := elem_len P R (KR.empty.elems P R ts) t
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Nat.add_zero, List.length_append, List.length_cons, List.length_nil]
    refine ⟨by omega, by omega, by rw [h3]; simp [i3]⟩

theorem keyRunRep_empty (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    KeyRunRep nodes heap
      (eval.query.astep.lists.KeyRun.mk (alloc.vec.Vec.new eval.outcome.Place) false false true
        (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new eval.query.astep.lists.Choice)) KR.empty :=
  ⟨by simp [alloc.vec.Vec.new, KR.empty], rfl, rfl, rfl, by simp [alloc.vec.Vec.new, KR.empty],
    by simp [alloc.vec.Vec.new, KR.empty]⟩

open Lemma.eval.query.astep.lists

def elementBody (a : At) (v n : Usize) (z : ScanState) :=
  keys_of_list_loop0.body a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request
    a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
    a.look.reps a.look.limit a.place a.rho v n z.1 z.2.1 z.2.2.1 z.2.2.2

def ElementVisit (base : eval.heap.Heap) (P : Program) (a : At) (v : Usize) (R : Place → ARep) (ts : List Thunk)
    (z : ScanState) (out : ControlFlow ScanState ScanEnd) :=
  match out with
  | .done _ => True
  | .cont (h,r,_,_) =>
    KeyRunRep a.ctx.program.exprs.nodes.val z.1 z.2.1 (KR.empty.elems P R (ts.take z.2.2.2.val)) ∧
    ∃ ans extra count, element_keys z.1 a v z.2.2.2 z.2.1 = ok (ans,h,r) ∧
      z.2.1.reads.val.length + 1 + extra ≤ (ts.map (elemReads P R)).sum ∧
      z.2.1.pool.val.length + count ≤ (ts.map fun t => (elemVals R t).length).sum ∧
      z.1.cells.val.length + 2 + extra ≤ base.cells.val.length + (ts.map (elemGrow P R)).sum ∧
      ElementScan P a z.1 v z.2.2.2 z.2.1 extra count

abbrev freshKeyRun : KeyRun :=
  ⟨alloc.vec.Vec.new _,false,false,true,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def ElementVisits (P : Program) (a : At) (v n : Usize) (R : Place → ARep) (ts : List Thunk)
    (h : eval.heap.Heap) :=
  Machine.History (elementBody a v n) (ElementVisit h P a v R ts) (h,freshKeyRun,none,0#usize)

/-- **The loop of `keys_of_list` over the elements** (lines 625 to 632): `element_keys` per
element while there is no error and `every` holds. -/
theorem elems_loop_spec (atc : eval.query.astep.lists.At) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs atc.ctx.program.exprs.nodes.val) (hpe : PureEnvR atc.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep atc.ctx.program.exprs.nodes.val heap atc.look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep atc.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    {n : Usize} (hnl : n.val = ts.length)
    (hKP : ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ u ∈ elemVals (fun p => (R p).rep) t, ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps)
    (hroomH : heap.cells.val.length + (ts.map (elemGrow c.prog fun p => (R p).rep)).sum + 2 ^ 45 + 1 ≤
      Usize.max)
    (hroomR : (ts.map (elemReads c.prog fun p => (R p).rep)).sum ≤ Usize.max)
    (hroomP : (ts.map fun t => (elemVals (fun p => (R p).rep) t).length).sum < Usize.max)
    (hroomS : ts.length + 1 < Usize.max) :
    eval.query.astep.lists.keys_of_list_loop0 heap atc.ctx.program atc.ctx.annotations
      atc.ctx.tables atc.ctx.request atc.look.ctx.program atc.look.ctx.annotations
      atc.look.ctx.tables atc.look.ctx.request atc.look.reps atc.look.limit atc.place atc.rho v n
      (eval.query.astep.lists.KeyRun.mk (alloc.vec.Vec.new eval.outcome.Place) false false true
        (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new eval.query.astep.lists.Choice)) none
      0#usize ⦃ r =>
      ElementVisits c.prog atc v n (fun p => (R p).rep) ts heap r ∧
      ∃ k ≤ ts.length,
        Grew atc.ctx.program.exprs.nodes.val heap r.1
          ((ts.take k).map (elemGrow c.prog fun p => (R p).rep)).sum ∧
        (r.2.2 = none → KeyRunRep atc.ctx.program.exprs.nodes.val r.1 r.2.1
            (KR.empty.elems c.prog (fun p => (R p).rep) (ts.take k)) ∧
          (k = ts.length ∨ (KR.empty.elems c.prog (fun p => (R p).rep) (ts.take k)).every = false) ∧
          ∀ t ∈ ts.take k, ElemLooked gv R c.prog t) ∧
        (∀ q, r.2.2 = some q → ∃ i t, ts[i]? = some t ∧
          (KR.empty.elems c.prog (fun p => (R p).rep) (ts.take i)).every = true ∧
          (∀ t' ∈ ts.take i, ElemLooked gv R c.prog t') ∧
          ElemErr atc.ctx.program.exprs.nodes.val r.1 gv R c.prog t q) ⦄ := by
  set nodes := atc.ctx.program.exprs.nodes.val with hnodes
  set G := ts.map (elemGrow c.prog (fun p => (R p).rep)) with hG
  unfold eval.query.astep.lists.keys_of_list_loop0
  apply Machine.history
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun ×
        Option eval.outcome.Place × Usize =>
      if x.2.2.1.isSome then 0 else if x.2.1.every then ts.length + 1 - x.2.2.2.val else 0)
    (inv := fun x => x.2.2.2.val ≤ ts.length ∧ Grew nodes heap x.1 (G.take x.2.2.2.val).sum ∧
      (x.2.2.1 = none → KeyRunRep nodes x.1 x.2.1 (KR.empty.elems c.prog (fun p => (R p).rep) (ts.take x.2.2.2.val)) ∧
        ∀ t ∈ ts.take x.2.2.2.val, ElemLooked gv R c.prog t) ∧
      (∀ q, x.2.2.1 = some q → ∃ i t, ts[i]? = some t ∧
          (KR.empty.elems c.prog (fun p => (R p).rep) (ts.take i)).every = true ∧
          (∀ t' ∈ ts.take i, ElemLooked gv R c.prog t') ∧
          ElemErr nodes x.1 gv R c.prog t q))
  · rintro ⟨h, rn, need, k⟩ ⟨hk, hg, hok, herr⟩
    simp only at hk hg hok herr ⊢
    unfold eval.query.astep.lists.keys_of_list_loop0.body
    have hGl : G.length = ts.length := by simp [hG]
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨trivial,k.val, hk, by rw [List.map_take]; exact hg, fun h => (by cases h), herr⟩
    | none =>
    obtain ⟨hrn, hlk⟩ := hok rfl
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    cases hev : rn.every with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨trivial,k.val, hk, by rw [List.map_take]; exact hg, fun _ => ⟨hrn, Or.inr ?_, hlk⟩,
        fun q hq => by cases hq⟩
      rw [← hrn.2.2.2.1, hev]
    | true =>
    simp only [↓reduceIte]
    by_cases hlt : k < n
    · have hlt' : k.val < ts.length := by scalar_tac
      obtain ⟨t, ht⟩ : ∃ t, ts[k.val]? = some t := ⟨_, List.getElem?_eq_getElem hlt'⟩
      simp only [hlt, ↓reduceIte]
      have hat : eval.query.astep.lists.At.mk
          (eval.context.Ctx.mk atc.ctx.program atc.ctx.annotations atc.ctx.tables atc.ctx.request)
          (eval.query.astep.Look.mk (eval.context.Ctx.mk atc.look.ctx.program
            atc.look.ctx.annotations atc.look.ctx.tables atc.look.ctx.request) atc.look.reps
            atc.look.limit) atc.place atc.rho = atc := rfl
      rw [hat]
      obtain ⟨hl1, hl2, hl3⟩ := elems_len c.prog (fun p => (R p).rep) (ts.take k.val)
      have htk : (ts.take k.val).length = k.val := by simp; omega
      rw [htk] at hl3
      have hGk : G[k.val]? = some (elemGrow c.prog (fun p => (R p).rep) t) := by simp [hG, ht]
      have hsG : (G.take k.val).sum + elemGrow c.prog (fun p => (R p).rep) t ≤ G.sum := by
        rw [← sum_take_succ hGk]; exact sum_take_le _ _
      have hsR : ((ts.take k.val).map (elemReads c.prog (fun p => (R p).rep))).sum + elemReads c.prog (fun p => (R p).rep) t ≤
          (ts.map (elemReads c.prog (fun p => (R p).rep))).sum := by
        rw [List.map_take, ← sum_take_succ (by simp [ht])]; exact sum_take_le _ _
      have hsP : ((ts.take k.val).map fun t => (elemVals (fun p => (R p).rep) t).length).sum + (elemVals (fun p => (R p).rep) t).length ≤
          (ts.map fun t => (elemVals (fun p => (R p).rep) t).length).sum := by
        rw [List.map_take, ← sum_take_succ (by simp [ht])]; exact sum_take_le _ _
      have hc := hg.2.2.1
      have hEG : elemGrow c.prog (fun p => (R p).rep) t = 2 + ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum := rfl
      have hER : elemReads c.prog (fun p => (R p).rep) t = 1 + ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum := rfl
      obtain ⟨⟨r2, heap1, kr⟩, he, scan, hge, heok, heerr⟩ := spec_imp_exists
        (element_keys_spec atc hn (hpe.grew hg) (readRepsRep_mono hg.1 hrr) hsz
          (valueRep_mono (nodesMono_refl _) hg.1 hv) hts ht hrn hl3 (by omega)
          (hKP t (List.mem_of_getElem? ht))
          (fun _ => ⟨by omega, by omega, by omega, by omega⟩))
      simp only [he, bind_ok, Std.uncurry_apply_pair]
      have hg' : Grew nodes heap heap1 (G.take (k.val + 1)).sum := by
        rw [sum_take_succ hGk]
        exact hg.trans (by rw [hEG]; exact hge)
      have charge : h.cells.val.length + elemGrow c.prog (fun p => (R p).rep) t ≤ heap.cells.val.length + G.sum := by omega
      have reads := hrn.1.length_eq.le.trans hl1
      have pool := hrn.2.2.2.2.2.length_eq.le.trans hl2
      cases r2 with
      | Ok _ =>
        obtain ⟨hR1, hlk1, hlk2⟩ := heok rfl
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨⟨hrn,_,_,_,he,by dsimp only; omega,by dsimp only; omega,by rw [hEG,← Nat.add_assoc] at charge; exact charge,scan⟩,
          by scalar_tac, by rw [hk1]; exact hg', fun _ => ⟨?_, ?_⟩, fun q hq => (by cases hq), ?_⟩
        · rw [hk1, take_succ_of ht, elems_snoc]
          exact hR1
        · intro t' ht'
          rw [hk1, take_succ_of ht] at ht'
          rcases List.mem_append.mp ht' with ht' | ht'
          · exact hlk t' ht'
          · rw [List.mem_singleton] at ht'
            subst ht'
            exact ⟨hlk1, hlk2⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
      | Err q =>
        have hee := heerr q rfl
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨⟨hrn,_,_,_,he,by dsimp only; omega,by dsimp only; omega,by rw [hEG,← Nat.add_assoc] at charge; exact charge,scan⟩,
          by scalar_tac, by rw [hk1]; exact hg', fun h => (by cases h), fun q' hq' => ?_, ?_⟩
        · cases hq'
          exact ⟨k.val, t, ht, by rw [← hrn.2.2.2.1, hev], hlk, hee⟩
        · simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hkn : k.val = ts.length := by scalar_tac
      refine ⟨trivial,k.val, hk, by rw [List.map_take]; exact hg, fun _ => ⟨hrn, Or.inl hkn, hlk⟩,
        fun q hq => by cases hq⟩
  · refine ⟨by simp, (Grew.refl hpe.2.2.1).mono (by simp), fun _ => ⟨?_, by simp⟩,
      fun q hq => by cases hq⟩
    simpa [KR.elems] using keyRunRep_empty nodes heap

end Lemma.Link.QueryLists
