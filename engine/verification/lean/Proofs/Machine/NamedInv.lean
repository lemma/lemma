module
public import Proofs.Machine.Named
public import Proofs.Machine.Supplied
public import Proofs.Encode.Request
public import Proofs.Steps.GivenCursor

/-! The model of `NamedPaths` (`NamedModel`), but for its step: what is found is right for a heap
and a memo (`NInv`), it only grows (`NExt`), and the cursors that a place may be stepped with
(`NCursor`): 0, the cursor that a `Need` of `eval.steps.step` gave for a place that is no supplied
`given`, and the cursor that a `Need` of `step_given` gave for a supplied `given`, with what was
known of the paths of its value then. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

/-! ## What is found -/

/-- An index holds its paths in one order. -/
theorem IxRep.unique {ix : eval.paths.PathIndex} {a b : List Usize} (ha : IxRep ix a)
    (hb : IxRep ix b) : a = b := by
  unfold IxRep at ha hb
  split at ha
  · rename_i heq
    rw [heq] at hb
    simp only at hb
    rw [ha, hb]
  · rename_i t heq
    rw [heq] at hb
    simp only at hb
    have h := ha.2.1.symm.trans hb.2.1
    have hinj : Function.Injective (fun p : Usize => (p, 0#usize, 0#usize)) :=
      fun x y hxy => (Prod.mk.inj hxy).1
    exact List.map_injective_iff.mpr hinj h

/-- Distinct keys that a request names are at most the paths of the request. -/
theorem nodup_reqPaths_le {c : Ctx} (hR : c.RequestRepresentable) {ks : List Key}
    (hn : ks.Nodup) (hs : ∀ k ∈ ks, k ∈ c.reqPaths) : ks.length ≤ c.requestPaths := by
  have hfin : c.reqPaths.Finite := Encode.reqPaths_finite hR
  have hsub : (↑ks.toFinset : Set Key) ⊆ c.reqPaths := fun k hk => hs k (by simpa using hk)
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn] at this
  exact this

/-- The paths found are paths of the request, each found once. -/
theorem FoundRep.length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx}
    {M : Memo} {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize}
    {As : List FAbs} (h : FoundRep nodes heap c M ix found qs As) (hw : WfHeap nodes heap)
    (hR : c.RequestRepresentable) : found.length ≤ c.requestPaths := by
  have key : ∀ (i : Nat) (A : FAbs), As[i]? = some A → ∃ q : Usize, qs[i]? = some q ∧
      PathRep heap q.val A.1 ∧
      A.1 ∈ c.reqPaths := by
    intro i A hA
    have hi : i < As.length := (List.getElem?_eq_some_iff.mp hA).1
    have hif : i < found.length := by rw [← h.lenA]; exact hi
    have hiq : i < qs.length := by rw [h.lenq]; exact hif
    obtain ⟨hp, hr, -⟩ := h.ent i _ _ A (List.getElem?_eq_getElem hiq)
      (List.getElem?_eq_getElem hif) hA
    exact ⟨_, List.getElem?_eq_getElem hiq, hp, hr⟩
  have hn : (As.map (·.1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    obtain ⟨q, hq, hp, -⟩ := key i _ (List.getElem?_eq_getElem hi)
    obtain ⟨q', hq', hp', -⟩ := key j _ (List.getElem?_eq_getElem hj)
    rw [hij] at hp
    have e : q = q' := UScalar.eq_of_val_eq (given_pathRep_inj hw hp hp')
    subst e
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 h.ix.nodup).mp
      (hq.trans hq'.symm)
    exact Fin.ext this
  have := nodup_reqPaths_le hR hn (fun k hk => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hA
    exact (key i A hi).choose_spec.2.2)
  rw [List.length_map, h.lenA] at this
  exact this

/-- What is found of the paths that supplied values name is right, for a heap and a memo: the
facts of the paths, the instances found, and no more paths than the request names. -/
def NInv (ctx : eval.context.Ctx) (c : Ctx) (heap : eval.heap.Heap) (M : Memo)
    (n : eval.paths.NamedPaths) : Prop :=
  (∃ ps, PathsInv ctx heap c n.paths ps) ∧
  (∃ qs As, FoundRep ctx.program.exprs.nodes.val heap c M n.index n.found.val qs As) ∧
  n.found.val.length ≤ c.requestPaths

/-- What is found only grows: the paths found, in the order that they were found. -/
def NExt (a b : eval.paths.NamedPaths) : Prop :=
  a = b ∨ (a.found.val <+: b.found.val ∧
    ∃ qs qs', IxRep a.index qs ∧ IxRep b.index qs' ∧ qs <+: qs')

theorem NExt.trans {a b d : eval.paths.NamedPaths} (h : NExt a b) (h' : NExt b d) :
    NExt a d := by
  rcases h with rfl | ⟨hf, qs, qs', ha, hb, hq⟩
  · exact h'
  · rcases h' with rfl | ⟨hf', qs1, qs2, hb', hd, hq'⟩
    · exact .inr ⟨hf, qs, qs', ha, hb, hq⟩
    · obtain rfl := IxRep.unique hb hb'
      exact .inr ⟨hf.trans hf', qs, qs2, ha, hd, hq.trans hq'⟩

theorem NExt.found {a b : eval.paths.NamedPaths} (h : NExt a b) :
    a.found.val <+: b.found.val := by
  rcases h with rfl | ⟨hf, -⟩
  · exact List.prefix_refl _
  · exact hf

/-- The paths of an index that has grown extend those of the index before. -/
theorem NExt.paths {a b : eval.paths.NamedPaths} (h : NExt a b) {qs qs' : List Usize}
    (ha : IxRep a.index qs) (hb : IxRep b.index qs') : qs <+: qs' := by
  rcases h with rfl | ⟨-, q1, q2, ha', hb', hq⟩
  · rw [IxRep.unique ha hb]
  · rw [IxRep.unique ha ha', IxRep.unique hb hb']
    exact hq

theorem NInv.mono {ctx : eval.context.Ctx} {c : Ctx} {heap heap' : eval.heap.Heap} {M M' : Memo}
    {n : eval.paths.NamedPaths} (h : NInv ctx c heap M n) (he : HeapExtends heap heap')
    (hM : M.Le M') : NInv ctx c heap' M' n := by
  obtain ⟨⟨ps, hI⟩, ⟨qs, As, hF⟩, hl⟩ := h
  exact ⟨⟨ps, hI.mono he⟩, ⟨qs, As, hF.mono he hM⟩, hl⟩

/-- Nothing is found at first. -/
theorem named_new (ctx : eval.context.Ctx) (c : Ctx) (heap : eval.heap.Heap) (M : Memo) :
    ∃ n, eval.paths.NamedPaths.new ctx.program.root = ok n ∧ NInv ctx c heap M n ∧
      n.found.val.length = 0 := by
  obtain ⟨ix1, hix1, hrep1⟩ := spec_imp_exists ix_new
  refine ⟨eval.paths.NamedPaths.mk
    (eval.paths.Paths.mk ctx.program.root ix1 (alloc.vec.Vec.new eval.paths.PathFacts)) ix1
    (alloc.vec.Vec.new eval.paths.Found), ?_, ⟨⟨[], ?_⟩, ⟨[], [], ?_⟩, ?_⟩, rfl⟩
  · unfold eval.paths.NamedPaths.new eval.paths.Paths.new
    simp only [hix1, bind_ok]
  · refine ⟨rfl, hrep1, rfl, fun h => (h rfl).elim, ?_, ?_, ?_⟩
    · intro i p f hp
      simp at hp
    · intro p hp
      simp at hp
    · intro p hp
      simp at hp
  · refine ⟨hrep1, rfl, rfl, ?_⟩
    intro t q f A hq
    simp at hq
  · exact Nat.zero_le _

/-! ## The cursors -/

/-- The request supplies the value of a `given` that no application binds. -/
def Supplied (c : Ctx) (π : Place) : Prop :=
  ∃ l fb rv, π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    c.req (π.frame.instance.path ++ [.label l]) = some rv

/-- The cursor that a `Need` of the rule of a supplied `given` gave: a run of `step_given` from 0
gave it, with what was known of the paths of the value then, in a heap and a memo that these
extend. -/
def GivenCur (ctx : eval.context.Ctx) (c : Ctx) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (n : eval.paths.NamedPaths) (k : Usize) :
    Prop :=
  ∃ (heapA heap1 : eval.heap.Heap) (memo0 : eval.outcome.Memo) (es0 : List Entry) (π : Place)
    (lu : Usize) (fbu : Option Usize) (l : Nat) (fb : Option Expr) (D : Definition)
    (m : MemberDecl) (rv : ReqVal) (key rvu : Usize) (n0 : eval.paths.NamedPaths)
    (qs0 : List Usize) (known : eval.given.KnownPaths) (q : eval.outcome.Place),
    StepEnv ctx heapA c memo0 es0 ∧ HeapExtends heapA heap1 ∧
    PlaceRep ctx.program.exprs.nodes.val heapA place π ∧
    ctx.program.exprs.nodes.val[place.expr.val]? = some (.Given lu fbu) ∧
    π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    c.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    c.req (π.frame.instance.path ++ [.label l]) = some rv ∧
    PathRep heapA key.val (π.frame.instance.path ++ [.label l]) ∧
    eval.request.Request.lookup ctx.request key = ok (some rvu) ∧
    IxRep n0.index qs0 ∧
    KnownMade c heapA ctx.request rvu (Shape c π.frame.instance.definition l m.ty rv)
      n0.found.val qs0 known ∧
    eval.given.step_given ctx heapA memo0 place (lu, fbu) 0#usize known =
      ok (.Need q k, heap1) ∧
    HeapExtends heap1 heap ∧ memo0.entries.val <+: memo.entries.val ∧ NExt n0 n

/-- The cursors that a place may be stepped with. -/
def NCursor (ctx : eval.context.Ctx) (c : Ctx) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (n : eval.paths.NamedPaths) (k : Usize) :
    Prop :=
  k = 0#usize ∨ ∃ π, PlaceRep ctx.program.exprs.nodes.val heap place π ∧
    ((¬ Supplied c π ∧ CursorFrom ctx c place heap memo k) ∨ GivenCur ctx c place heap memo n k)

theorem _root_.Lemma.Link.CursorFrom.mono {ctx : eval.context.Ctx} {c : Ctx}
    {place : eval.outcome.Place}
    {heap heap' : eval.heap.Heap} {memo memo' : eval.outcome.Memo} {k : Usize}
    (h : CursorFrom ctx c place heap memo k) (he : HeapExtends heap heap')
    (hm : memo.entries.val <+: memo'.entries.val) : CursorFrom ctx c place heap' memo' k := by
  cases h with
  | start => exact .start _ _
  | need hc henv hrep hst hext hpre =>
    exact .need hc henv hrep hst (heapExtends_trans hext he) (hpre.trans hm)

theorem NCursor.mono {ctx : eval.context.Ctx} {c : Ctx} {place : eval.outcome.Place}
    {heap heap' : eval.heap.Heap} {memo memo' : eval.outcome.Memo}
    {n n' : eval.paths.NamedPaths} {k : Usize} (h : NCursor ctx c place heap memo n k)
    (he : HeapExtends heap heap') (hm : memo.entries.val <+: memo'.entries.val)
    (hx : NExt n n') : NCursor ctx c place heap' memo' n' k := by
  rcases h with h | ⟨π, hp, h⟩
  · exact .inl h
  · refine .inr ⟨π, Lemma.Link.HeapSpec.heapExtends_place he hp, ?_⟩
    rcases h with ⟨hns, hc⟩ | ⟨heapA, heap1, memo0, es0, π0, lu, fbu, l, fb, D, m, rv, key, rvu, n0,
      qs0, known, q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    · exact .inl ⟨hns, hc.mono he hm⟩
    · exact .inr ⟨heapA, heap1, memo0, es0, π0, lu, fbu, l, fb, D, m, rv, key, rvu, n0, qs0,
        known, q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        heapExtends_trans h14 he, h15.trans hm, h16.trans hx⟩

end Lemma.Machine
