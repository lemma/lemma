module
public import Proofs.Query.RustGraphKnownWalk
public import Proofs.Steps.GivenContext
public import Proofs.QueryClosureWalk
public import Proofs.Query.RustGraphKnownPrefix
public import Proofs.Encode.IntakePaths2
public import Proofs.Encode.IntakeSite
public import Proofs.QueryDemandOrderClass
public import Proofs.EvidenceOfPlan
public import Proofs.Steps.GivenRequest

/-! Part C6b of goal 5: `graph::has_fallback`, whether the member `l` of `d` is a `given` with a
fallback (`Closure.HasFallback`, `has_fallback_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.HeapSpec

theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (he : ExprRep nodes i x) : ∃ n, nodes[i]? = some n := by
  cases he <;> exact ⟨_, by assumption⟩

/-- The expression of a node is a `given` of `l` with a fallback exactly when the node is one. -/
theorem expr_given_iff {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (he : ExprRep nodes i x) {n : ir.program.Node} (hn : nodes[i]? = some n) (l : Usize) :
    (∃ e, x = .given l.val (some e)) ↔ ∃ u j, n = .Given u (some j) ∧ u.val = l.val := by
  constructor
  · rintro ⟨e, rfl⟩
    cases he with
    | givenSome h hl _ =>
      rw [hn] at h
      exact ⟨_, _, Option.some.inj h, hl.1⟩
  · rintro ⟨u, j, rfl, hu⟩
    cases he <;> simp_all [NatRep]

/-- **`has_fallback`**: the member `l` of `d` is a `given` with a fallback. -/
theorem has_fallback_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (d l : Usize) :
    eval.query.graph.has_fallback ctx d l ⦃ b => (b = true ↔ HasFallback P d.val l.val) ⦄ := by
  unfold eval.query.graph.has_fallback
  refine spec_bind (given_member hp hT d l) ?_
  intro o ho
  cases hD : P.definitions[d.val]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    simp only [spec_ok]
    simp [HasFallback, hD]
  | some D =>
    rw [hD] at ho
    dsimp only at ho
    cases hm : D.member l.val with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst ho
      simp only [spec_ok]
      simp [HasFallback, hD, hm]
    | some md =>
      rw [hm] at ho
      dsimp only at ho
      obtain ⟨m, rfl, hrep⟩ := ho
      obtain ⟨-, -, -, he⟩ := hrep
      have hiff : ∀ b, (b = true ↔ ∃ e, md.expr = .given l.val (some e)) →
          (b = true ↔ HasFallback P d.val l.val) := by
        intro b hb
        rw [hb]
        constructor
        · rintro ⟨e, he'⟩
          exact ⟨D, md, e, hD, hm, he'⟩
        · rintro ⟨D', m', e, hD', hm', he'⟩
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hm] at hm'
          obtain rfl := Option.some.inj hm'
          exact ⟨e, he'⟩
      refine spec_mono (P₀ := fun b => (b = true ↔ ∃ e, md.expr = .given l.val (some e))) ?_
        (fun b hb => hiff b hb)
      obtain ⟨n, hn⟩ := exprRep_node he
      have hg := expr_given_iff he hn l
      dsimp only
      rw [vec_index_ok hn, bind_ok]
      rw [hg]
      cases n <;> try (simp; done)
      rename_i u o
      cases o with
      | none => simp
      | some j =>
        dsimp only
        by_cases hul : u = l
        · subst hul
          simp
        · simp only [hul, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨u', j', h1, h2⟩
          simp only [ir.program.Node.Given.injEq, Option.some.injEq] at h1
          exact hul (h1.1 ▸ UScalar.eq_of_val_eq h2)

theorem map_zeroToOne (k : Key) : k.map QueryCanon.zeroToOne = Demand.zeroToOne k := by
  unfold Demand.zeroToOne
  congr 1
  funext s
  rcases s with l | n | j
  · rfl
  · rfl
  · rcases j with _ | j <;> rfl

/-- The site of the evidence of the plan is one definition. -/
theorem site_fun {P : Program} {A : Annotations} {p : Key} {d d' : Nat}
    (h : Site P (Evidence.ofPlan P A) p d) (h' : Site P (Evidence.ofPlan P A) p d') : d = d' := by
  have hs := Evidence.ofPlan_sitesRight P A
  have h1 := (hs p d).mpr h
  have h2 := (hs p d').mpr h'
  rw [h1] at h2
  exact Option.some.inj h2

/-- `KeyOfFallback` of a key that ends in a label at a site: the member has a fallback. -/
theorem keyOfFallback_snoc {P : Program} {A : Annotations} {p : Key} {l : Nat} :
    (Evidence.ofPlan P A).KeyOfFallback P (p ++ [.label l]) ↔
      ∃ d, (Evidence.ofPlan P A).site p = some d ∧ HasFallback P d l := by
  constructor
  · rintro ⟨p', l', d, D, m, e, hk, hs, hD, hm, he⟩
    obtain ⟨rfl, h2⟩ := List.append_inj' hk rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at h2
    subst h2
    exact ⟨d, hs, D, m, e, hD, hm, he⟩
  · rintro ⟨d, hs, D, m, e, hD, hm, he⟩
    exact ⟨p, l, d, D, m, e, rfl, hs, hD, hm, he⟩

/-- **`key_of_fallback`**: the key with every position `0` made `1` is a key of a member with a
fallback (`Evidence.KeyOfFallback`). -/
theorem key_of_fallback_hit {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {P : Program}
    {A : Annotations} (hca : Encode.CtxAgree ctx P A) (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (key : Usize) {k : Key} (hk : PathRep heap key.val k)
    (held : ∃ i, PathRep heap i (Demand.zeroToOne k)) :
    eval.query.graph.key_of_fallback ctx heap key ⦃ r => r.2 = heap ∧
      (r.1 = true ↔ (Evidence.ofPlan P A).KeyOfFallback P (Demand.zeroToOne k)) ⦄ := by
  obtain ⟨i, hi⟩ := held
  unfold eval.query.graph.key_of_fallback
  refine spec_bind (zero_to_one_hit hw key k hk (by rwa [map_zeroToOne])) ?_
  rintro ⟨one, heap1⟩ ⟨same, hp1, -⟩
  dsimp only at hp1 ⊢
  dsimp only at same
  subst heap1
  rw [map_zeroToOne] at hp1
  refine spec_bind (Encode.path_segments_spec heap hw one _ hp1) ?_
  rintro segs ⟨hs, -⟩
  have hlen : segs.val.length = (Demand.zeroToOne k).length := hs.length_eq
  have hzl : (Demand.zeroToOne k).length = k.length := by simp [Demand.zeroToOne]
  have hemp : alloc.vec.Vec.is_empty segs = ok (decide (segs.val = [])) := by
    unfold alloc.vec.Vec.is_empty
    simp [List.length_eq_zero_iff]
  rw [hemp, bind_ok]
  by_cases he : segs.val = []
  · simp only [he, decide_true, ↓reduceIte, spec_ok]
    refine ⟨by trivial, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨p, l, d, D, m, e, hk', -⟩
    rw [he] at hs
    have := hs.length_eq
    rw [hk'] at this
    simp at this
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < segs.val.length := List.length_pos_iff.mpr he
  obtain ⟨q, sl, hq⟩ : ∃ q sl, Demand.zeroToOne k = q ++ [sl] := by
    have : Demand.zeroToOne k ≠ [] := by
      intro h; rw [h] at hlen; exact he (List.eq_nil_of_length_eq_zero (by simpa using hlen))
    exact ⟨_, _, (List.dropLast_append_getLast this).symm⟩
  have hql : q.length + 1 = segs.val.length := by rw [hlen, hq]; simp
  have hkl : q.length + 1 = k.length := by rw [hql, hlen, hzl]
  obtain ⟨last, hsub, hlv⟩ := usize_sub_ok (x := alloc.vec.Vec.len segs) (y := 1#usize)
    (by simp; omega)
  have hlv' : last.val = q.length := by simp at hlv; omega
  rw [hsub, bind_ok]
  rw [hq] at hs
  have hg := given_forall₂_getElem? hs q.length
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hg
  obtain ⟨s0, hs0, hrep⟩ : ∃ s0, segs.val[q.length]? = some s0 ∧ SegRep s0 sl := by
    cases h0 : segs.val[q.length]? with
    | none => rw [h0] at hg; exact hg.elim
    | some s0 => rw [h0] at hg; exact ⟨s0, rfl, hg⟩
  rw [← hlv'] at hs0
  rw [vec_index_ok hs0, bind_ok]
  have hno : ∀ t : Segment, (∀ l, t ≠ .label l) →
      ¬ (Evidence.ofPlan P A).KeyOfFallback P (q ++ [t]) := by
    rintro t ht ⟨p, l, d, D, m, e, hk', -⟩
    obtain ⟨-, h2⟩ := List.append_inj' hk' rfl
    simp only [List.cons.injEq, and_true] at h2
    exact ht l h2
  cases s0 with
  | Application u =>
    simp only [spec_ok]
    refine ⟨by trivial, ?_⟩
    rw [hq]
    cases sl with
    | application n => simp only [Bool.false_eq_true, false_iff]; exact hno _ (by simp)
    | label _ => exact hrep.elim
    | position _ => exact hrep.elim
  | Position u =>
    simp only [spec_ok]
    refine ⟨by trivial, ?_⟩
    rw [hq]
    cases sl with
    | position n => simp only [Bool.false_eq_true, false_iff]; exact hno _ (by simp)
    | label _ => exact hrep.elim
    | application _ => exact hrep.elim
  | Label u =>
    cases sl with
    | application _ => exact hrep.elim
    | position _ => exact hrep.elim
    | label l =>
    have hul : u.val = l := hrep.1
    dsimp only
    refine spec_bind (path_of_prefix_hit hw (alloc.vec.Vec.deref segs) _
      (by simpa [alloc.vec.Vec.deref] using hs) (hq ▸ hp1) last
      (by simp; omega)) ?_
    rintro ⟨before, heap2⟩ ⟨same, hp2⟩
    dsimp only at hp2 ⊢
    dsimp only at same
    subst heap2
    rw [hlv', List.take_left' rfl] at hp2
    refine spec_bind (Encode.site_agree ctx heap hw before q hca hp2) ?_
    intro o ⟨hon, hos⟩
    rw [hq, keyOfFallback_snoc]
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨by trivial, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨d, hsd, -⟩
      exact hon rfl d ((Evidence.ofPlan_sitesRight P A q d).mp hsd)
    | some d =>
      dsimp only
      refine spec_bind (has_fallback_spec hca.prog hca.tables d u) ?_
      intro b hb
      rw [spec_ok]
      dsimp only
      refine ⟨by trivial, ?_⟩
      rw [hb, hul]
      have hsd := (Evidence.ofPlan_sitesRight P A q d.val).mpr (hos d rfl)
      constructor
      · intro h; exact ⟨d.val, hsd, h⟩
      · rintro ⟨d', hsd', h⟩
        rw [hsd] at hsd'
        rw [Option.some.inj hsd']
        exact h

/-- **`first_entry_is`**: the entry `i` of the request is the first with its key `k`. The panic (no
first entry) is excluded by an entry `i` of the key `k`. -/
theorem first_entry_is_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {f : Key → Option ReqVal} (hr : RequestRep heap ctx.request f) (k i : Usize)
    (hi : ∃ e, ctx.request.entries.val[i.val]? = some e ∧ e.1 = k) :
    eval.query.graph.first_entry_is ctx k i ⦃ b =>
      (b = true ↔ ∀ j < i.val, ∀ e, ctx.request.entries.val[j]? = some e → e.1 ≠ k) ⦄ := by
  unfold eval.query.graph.first_entry_is
  refine spec_bind (given_first_entry ctx.request k) ?_
  intro o ho
  rw [hr.2.2 k.val] at ho
  obtain ⟨e, he, hek⟩ := hi
  have hsome : (ctx.request.entries.val.findIdx? fun e => e.1.val == k.val).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨e, List.mem_of_getElem? he, by simp [hek]⟩
  cases o with
  | none => simp at ho; rw [← ho] at hsome; simp at hsome
  | some j =>
    simp only [Option.map_some] at ho
    rw [eq_comm, List.findIdx?_eq_some_iff_getElem] at ho
    obtain ⟨hjl, hjk, hbefore⟩ := ho
    rw [spec_ok]
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl j' hj' e' he' heq
      have := hbefore j' hj'
      rw [List.getElem?_eq_some_iff] at he'
      obtain ⟨hj'l, rfl⟩ := he'
      simp [heq] at this
    · intro h
      apply UScalar.eq_of_val_eq
      rcases Nat.lt_trichotomy j.val i.val with hlt | heq | hgt
      · exfalso
        refine h j.val hlt _ (List.getElem?_eq_getElem hjl) (UScalar.eq_of_val_eq ?_)
        simpa using hjk
      · exact heq
      · have := hbefore i.val hgt
        rw [List.getElem?_eq_some_iff] at he
        obtain ⟨hil, rfl⟩ := he
        simp [hek] at this

end Lemma.Link.QueryGraphKnown
