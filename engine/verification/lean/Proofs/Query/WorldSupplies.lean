module
public import Proofs.Query.WorldRepMono
public import Proofs.Query.GraphGivens
public import Proofs.Paths.At
public import Proofs.Paths.Facts
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenAt
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenRequest
public import Proofs.Encode.IntakePaths2
public import Proofs.Encode.IntakeKey

/-! `World::key_open` (`world.rs`), what `World::supplies` decides in the world of the requests that
widen the request: whether a request of that world may yet supply the member `l` of an instance
(`World.Supplies` of `Ctx.wideningCh`). The Rust reads the facts of the path of the instance (its
site with every position `0` made `1`, and whether it holds a position `0`), whether a request can
supply the member, whether the application that makes the instance binds it, whether its `given`
has no fallback, and, for a path without the position `0`, whether the request gives its key. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldSupplies

open Lemma.Ir Lemma.Link Lemma.Link.HeapSpec Lemma.Link.PathsSpec

/-! ## Keys alike but for their positions -/

/-- Two parts of keys alike: equal, or positions of at least 1. -/
def SegAlike (a b : Segment) : Prop :=
  a = b ∨ ∃ i j, a = .position i ∧ b = .position j ∧ 1 ≤ i ∧ 1 ≤ j

/-- The split of a relation of a list that ends in an element. -/
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {x : α} {l : List β}
    (h : List.Forall₂ R (a ++ [x]) l) : ∃ l0 y, l = l0 ++ [y] ∧ List.Forall₂ R a l0 ∧ R x y := by
  induction a generalizing l with
  | nil =>
    cases h with
    | cons h1 h2 =>
      cases h2
      exact ⟨[], _, rfl, .nil, h1⟩
  | cons s a ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨l0, y, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: l0, y, rfl, .cons h1 h3, h4⟩

/-- The split of a relation to a list that ends in an element. -/
theorem forall₂_snoc_right {α β : Type} {R : α → β → Prop} {b : List β} {y : β} {l : List α}
    (h : List.Forall₂ R l (b ++ [y])) : ∃ l0 x, l = l0 ++ [x] ∧ List.Forall₂ R l0 b ∧ R x y := by
  induction b generalizing l with
  | nil =>
    cases h with
    | cons h1 h2 =>
      cases h2
      exact ⟨[], _, rfl, .nil, h1⟩
  | cons s b ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨l0, x, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: l0, x, rfl, .cons h1 h3, h4⟩

theorem forall₂_append_one {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {x : α} {y : β} (hxy : R x y) : List.Forall₂ R (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem segAlike_of_matches {s t t' : Segment} (h : Segment.Matches s t)
    (h' : Segment.Matches s t') : SegAlike t t' := by
  rcases s with l | n | j
  · simp only [Segment.Matches] at h h'
    subst h h'
    exact Or.inl rfl
  · simp only [Segment.Matches] at h h'
    subst h h'
    exact Or.inl rfl
  · rcases j with _ | j
    · obtain ⟨i, rfl, hi⟩ := h
      obtain ⟨i', rfl, hi'⟩ := h'
      exact Or.inr ⟨i, i', rfl, rfl, hi, hi'⟩
    · simp only [Segment.Matches] at h h'
      subst h h'
      exact Or.inl rfl

/-- Two keys that one key matches are alike. -/
theorem alike_of_matches {k q q' : Key} (h : Key.Matches k q) (h' : Key.Matches k q') :
    List.Forall₂ SegAlike q q' := by
  induction h generalizing q' with
  | nil => cases h'; exact .nil
  | cons hs _ ih =>
    cases h' with
    | cons hs' h2 => exact .cons (segAlike_of_matches hs hs') (ih h2)

/-- A key with no position `0` matches only itself. -/
theorem matches_eq_of_no_zero {k q : Key} (hz : Segment.position 0 ∉ k) (h : Key.Matches k q) :
    q = k := by
  induction h with
  | nil => rfl
  | @cons s t k' q' hs _ ih =>
    simp only [List.mem_cons, not_or] at hz
    rw [ih hz.2]
    congr 1
    rcases s with l | n | j
    · simp only [Segment.Matches] at hs; exact hs.symm
    · simp only [Segment.Matches] at hs; exact hs.symm
    · rcases j with _ | j
      · exact absurd rfl hz.1
      · simp only [Segment.Matches] at hs; exact hs.symm

/-- A key matches the key with every position `0` made `1`. -/
theorem matches_one (k : Key) : Key.Matches k (Key.one k) := by
  induction k with
  | nil => exact .nil
  | cons s k ih =>
    show List.Forall₂ Segment.Matches (s :: k) (s.one :: Key.one k)
    refine .cons ?_ ih
    rcases s with l | n | j
    · simp [Segment.Matches, Segment.one]
    · simp [Segment.Matches, Segment.one]
    · rcases j with _ | j
      · exact ⟨1, rfl, le_refl 1⟩
      · simp [Segment.Matches, Segment.one]

theorem matches_application {y : Segment} {n : Nat} (h : Segment.Matches y (.application n)) :
    y = .application n := by
  rcases y with l | n' | j
  · simp [Segment.Matches] at h
  · simp only [Segment.Matches] at h
    exact h
  · rcases j with _ | j
    · obtain ⟨i, hi, -⟩ := h
      cases hi
    · simp [Segment.Matches] at h

/-- A run along a key is a run along every key alike it. -/
theorem run_alike {P : Program} {ev : Evidence} {d q : Nat} {a : Key} (h : Run P ev d a q) :
    ∀ {b : Key}, List.Forall₂ SegAlike a b → Run P ev d b q := by
  induction h with
  | nil => intro b hb; cases hb; exact .nil _
  | app ha _ ih =>
    intro b hb
    cases hb with
    | cons hs hr =>
      rcases hs with rfl | ⟨i, j, hi, -⟩
      · exact .app ha (ih hr)
      · cases hi
  | row hD hm hg ht hj _ ih =>
    intro b hb
    cases hb with
    | cons hs1 hr1 =>
      cases hr1 with
      | cons hs2 hr2 =>
        rcases hs1 with rfl | ⟨i, j', hi, -⟩
        · rcases hs2 with rfl | ⟨i, j', -, rfl, -, hj'⟩
          · exact .row hD hm hg ht hj (ih hr2)
          · exact .row hD hm hg ht hj' (ih hr2)
        · cases hi

/-- A key that `K` matches runs where `K` with every position `0` made `1` runs. -/
theorem run_matches {P : Program} {ev : Evidence} {d q : Nat} {K k0 : Key}
    (hm : Key.Matches K k0) : Run P ev d k0 q ↔ Run P ev d (Key.one K) q :=
  ⟨fun h => run_alike h (alike_of_matches hm (matches_one K)),
    fun h => run_alike h (alike_of_matches (matches_one K) hm)⟩

/-- A member is sealed at a key that `K` matches as it is sealed at `K` (`SealedOne`). -/
theorem sealed_matches {c : Ctx} {K k0 : Key} {l : Nat} (hm : Key.Matches K k0) :
    c.evidence.Sealed k0 l ↔ SealedOne c K l := by
  constructor
  · rintro ⟨q0, d, n, f, args, rfl, hs, ⟨o, hap⟩, hl⟩
    obtain ⟨K0, y, rfl, hq, hy⟩ := forall₂_snoc_right hm
    rw [matches_application hy]
    exact ⟨K0, d, n, o, f, args, rfl, (run_matches hq).mp ((site_eq_run c q0 d).mp hs), hap, hl⟩
  · rintro ⟨q, d, n, o, f, args, rfl, hrun, hap, hl⟩
    obtain ⟨q0, y, rfl, hq, hy⟩ := forall₂_snoc hm
    have : y = .application n := by simp only [Segment.Matches] at hy; exact hy.symm
    subst this
    exact ⟨q0, d, n, f, args, rfl, (site_eq_run c q0 d).mpr ((run_matches hq).mpr hrun), ⟨o, hap⟩,
      hl⟩

/-! ## Keys that a request does not give -/

/-- A key with every position `0` made `N`. -/
def subZero (N : Nat) (k : Key) : Key :=
  k.map fun s => if s = .position 0 then .position N else s

theorem matches_subZero (k : Key) {N : Nat} (hN : 1 ≤ N) : Key.Matches k (subZero N k) := by
  induction k with
  | nil => exact .nil
  | cons s k ih =>
    refine .cons ?_ ih
    rcases s with l | n | j
    · simp [Segment.Matches]
    · simp [Segment.Matches]
    · rcases j with _ | j
      · exact ⟨N, by simp, hN⟩
      · simp [Segment.Matches]

theorem subZero_inj {k : Key} (hz : Segment.position 0 ∈ k) {a b : Nat}
    (h : subZero a k = subZero b k) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
  have := congrArg (·[i]?) h
  simp [subZero, List.getElem?_map, hi] at this
  exact this

/-- The keys of a request of the heap are finitely many. -/
theorem req_finite {heap : eval.heap.Heap} {rq : eval.request.Request}
    {f : Key → Option Ir.ReqVal} (h : RequestRep heap rq f) : {k | f k ≠ none}.Finite := by
  have hsub : {k | f k ≠ none} ⊆ ⋃ e ∈ {e | e ∈ rq.entries.val}, {k | PathRep heap e.1.val k} := by
    intro k hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i, e, he, hp, -, -⟩ := (h.2.1 k x).mp hx
    exact Set.mem_biUnion (List.mem_of_getElem? he) hp
  refine Set.Finite.subset (Set.Finite.biUnion rq.entries.val.finite_toSet (fun e _ => ?_)) hsub
  exact Set.Subsingleton.finite (fun a ha b hb => given_pathRep_functional ha hb)

/-- A key with a position `0` matches keys that a request with finitely many keys does not give. -/
theorem exists_subZero_none {f : Key → Option Ir.ReqVal} (hfin : {k | f k ≠ none}.Finite)
    {P : Key} (hz : Segment.position 0 ∈ P) (l : Nat) :
    ∃ N, 1 ≤ N ∧ f (subZero N P ++ [.label l]) = none := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hinj : Function.Injective (fun n : Nat => subZero (n + 1) P ++ [.label l]) := by
    intro a b hab
    have := subZero_inj hz (List.append_cancel_right hab)
    omega
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hc (n + 1) (by omega)))

/-! ## What `key_open` decides -/

/-- What `key_open` decides of the member `l` of the instance at `K`: the definition of the site
at `K` with every position `0` made `1` has a member `l` that a request can supply, that the
application that makes the instance does not bind and whose `given` has no fallback, and `K` holds
a position `0` or the request does not give its key. -/
def Decides (c : Ctx) (K : Key) (l : Nat) : Prop :=
  ∃ d, Run c.prog c.evidence c.prog.root (Key.one K) d ∧
    (∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
      m.ty.Suppliable) ∧
    ¬ SealedOne c K l ∧
    (∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l none) ∧
    (Segment.position 0 ∈ K ∨ c.req (K ++ [.label l]) = none)

/-- **`World.Supplies` of the widening world is what `key_open` decides**: the site and `Sealed`
read a position only as at least 1, and a key with a position `0` matches keys that the request
does not give. -/
theorem supplies_iff {c : Ctx} (hfin : {k | c.req k ≠ none}.Finite) (Φ : Frame) (l : Nat) :
    (c.widening c.ann).Supplies Φ l ↔ Decides c Φ.instance.path l := by
  show (∃ k, Key.Matches (Φ.instance.path ++ [.label l]) k ∧ c.req k = none ∧
    c.evidence.KeyOfNoFallback c.prog k ∧ c.evidence.KeyOf c.prog k) ↔ _
  generalize Φ.instance.path = K
  have hsite : ∀ k0, Key.Matches K k0 → ∀ d, c.evidence.site k0 = some d ↔
      Run c.prog c.evidence c.prog.root (Key.one K) d :=
    fun k0 hm d => (site_eq_run c k0 d).trans (run_matches hm)
  constructor
  · rintro ⟨k, hm, hreq, hnf, hk⟩
    obtain ⟨k0, y, rfl, hm0, hy⟩ := forall₂_snoc hm
    have hyl : y = .label l := by simp only [Segment.Matches] at hy; exact hy.symm
    subst hyl
    obtain ⟨d, D, m, hs, hD, hm', hg, ht, hn⟩ := (Encode.keyOf_snoc _ _ k0 l).mp hk
    obtain ⟨p, l', d', D', m', he, hs', hD', hm'', hmg⟩ := hnf
    obtain ⟨rfl, hl'⟩ := List.append_inj' he (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    rw [hs] at hs'
    cases hs'
    refine ⟨d, (hsite _ hm0 d).mp hs, ⟨D, m, hD, hm', hg, ht⟩,
      fun h => hn ((sealed_matches hm0).mpr h), ⟨D', m', hD', hm'', hmg⟩, ?_⟩
    by_cases hz : Segment.position 0 ∈ K
    · exact .inl hz
    · rw [matches_eq_of_no_zero hz hm0] at hreq
      exact .inr hreq
  · rintro ⟨d, hrun, ⟨D, m, hD, hm, hg, ht⟩, hns, ⟨D', m', hD', hm', hmg⟩, hor⟩
    have build : ∀ k0, Key.Matches K k0 → c.req (k0 ++ [.label l]) = none →
        ∃ k, Key.Matches (K ++ [.label l]) k ∧ c.req k = none ∧
          c.evidence.KeyOfNoFallback c.prog k ∧ c.evidence.KeyOf c.prog k := by
      intro k0 hm0 hnone
      have hs := (hsite k0 hm0 d).mpr hrun
      exact ⟨k0 ++ [.label l], forall₂_append_one hm0 (by simp [Segment.Matches]), hnone,
        ⟨k0, l, d, D', m', rfl, hs, hD', hm', hmg⟩,
        (Encode.keyOf_snoc _ _ k0 l).mpr
          ⟨d, D, m, hs, hD, hm, hg, ht, fun h => hns ((sealed_matches hm0).mp h)⟩⟩
    by_cases hz : Segment.position 0 ∈ K
    · obtain ⟨N, hN, hnone⟩ := exists_subZero_none hfin hz l
      exact build _ (matches_subZero K hN) hnone
    · have hmK : Key.Matches K K := by
        have := matches_one K
        rwa [Key.one_of_not_mem hz] at this
      exact build K hmK (hor.resolve_left hz)

/-! ## The Rust -/

/-- **`given_without_fallback`**: the expression is the `given` of the member with no fallback. -/
theorem given_without_fallback_spec (ctx : eval.context.Ctx) (expr l : Usize) {X : Expr}
    (hX : ExprRep ctx.program.exprs.nodes.val expr.val X) :
    eval.query.world.given_without_fallback ctx expr l ⦃ b => b = true ↔ X = .given l.val none ⦄ := by
  unfold eval.query.world.given_without_fallback
  cases hX <;> rw [gv_index_ok (by assumption)] <;> simp only [bind_ok, spec_ok] <;>
    first
    | (simp; done)
    | (rename_i hl _
       obtain ⟨hl, -⟩ := hl
       subst hl
       simp only [decide_eq_true_eq, Expr.given.injEq, and_true]
       exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩)

/-- **`member_without_fallback`**: the member `l` of the definition `d` is a `given` with no
fallback. -/
theorem member_without_fallback_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hca : Encode.CtxAgree ctx P A) (d l : Usize) :
    eval.query.world.member_without_fallback ctx d l ⦃ r => r = true ↔ ∃ D m,
      P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧ m.expr = .given l.val none ⦄ := by
  unfold eval.query.world.member_without_fallback
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rcases hDl : P.definitions[d.val]? with _ | D
  · rw [hDl] at ho
    simp only at ho
    subst ho
    simp
  · rw [hDl] at ho
    simp only at ho
    rcases hmm : D.member l.val with _ | md
    · rw [hmm] at ho
      simp only at ho
      subst ho
      simp [hmm]
    · rw [hmm] at ho
      simp only at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      simp only
      refine spec_mono (given_without_fallback_spec ctx m.expr l hmr.2.2.2) ?_
      intro b hb
      rw [hb]
      simp [hmm]

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap}

/-- `World::facts`: the facts of a path, and the facts held after it. -/
theorem facts_spec (E : PEnv nodes W.ctx heap c) {pps : List Usize}
    (I : PathsInv W.ctx heap c W.paths pps) (path : Usize) (K : Key)
    (hp : PathRep heap path.val K) :
    eval.query.world.World.facts W heap path ⦃ r => FactsRep c heap r.1 K ∧
      ∃ p1 pps', r.2 = { W with paths := p1 } ∧ PathsInv W.ctx heap c p1 pps' ∧
        (path ∈ pps' ∨ path = 0#usize) ⦄ := by
  unfold eval.query.world.World.facts
  refine spec_bind (at_spec E I path K hp) ?_
  rintro ⟨pf, p1⟩ ⟨hf, pps', I', -, hin⟩
  simp only [uncurry]
  rw [spec_ok]
  exact ⟨hf, p1, pps', rfl, I', hin⟩

/-- **`World::key_open`** of the member `l` of an instance: `Decides`. Only the facts of the paths
change; the heap grows by at most the key of the member. -/
theorem key_open_spec (E : PEnv nodes W.ctx heap c) (hwe : WfExprs nodes) {pps : List Usize}
    (I : PathsInv W.ctx heap c W.paths pps) {inst : Usize} {J : Instance}
    (hJ : InstanceRep nodes heap inst.val J) {l : Usize} (hl : NatRep l l.val)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.key_open W heap inst l ⦃ r => (r.1 = true ↔ Decides c J.path l.val) ∧
      Lists.Grew nodes heap r.2.2 1 ∧
      ∃ p1 pps', r.2.1 = { W with paths := p1 } ∧ PathsInv W.ctx heap c p1 pps' ⦄ := by
  unfold eval.query.world.World.key_open
  refine spec_bind (gv_instance_path hJ) ?_
  intro path hpath
  refine spec_bind (facts_spec E I path J.path hpath) ?_
  rintro ⟨pf, W1⟩ ⟨hf, p1, pps', hW1, I', hin⟩
  dsimp only at hW1
  subst hW1
  simp only [uncurry]
  have hsite := hf.site
  have hkeep : ∀ (b : Bool) (h' : eval.heap.Heap), (b = true ↔ Decides c J.path l.val) →
      Lists.Grew nodes heap h' 1 →
      (ok (b, { W with paths := p1 }, h') : Result _) ⦃ r =>
        (r.1 = true ↔ Decides c J.path l.val) ∧ Lists.Grew nodes heap r.2.2 1 ∧
        ∃ p1 pps', r.2.1 = { W with paths := p1 } ∧ PathsInv W.ctx heap c p1 pps' ⦄ := by
    intro b h' hb hg
    rw [spec_ok]
    exact ⟨hb, hg, p1, pps', rfl, I'⟩
  have hg0 : Lists.Grew nodes heap heap 1 := (Lists.Grew.refl E.hw).mono (by omega)
  rcases hs : pf.site with _ | d
  · rw [hs] at hsite
    refine hkeep false heap ?_ hg0
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨d, hrun, -⟩
    exact hsite d hrun
  · rw [hs] at hsite
    have hdet : ∀ d', Run c.prog c.evidence c.prog.root (Key.one J.path) d' → d' = d.val :=
      fun d' h => (Run.det hsite h).symm
    refine spec_bind (may_supply_agree E.agree d l) ?_
    intro b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine hkeep false heap ?_ hg0
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨d', hrun, hmay, -⟩
      rw [hdet d' hrun] at hmay
      exact absurd (hb.mpr hmay) (by simp)
    | true =>
      simp only [↓reduceIte]
      have hmay := hb.mp rfl
      refine spec_bind (sealed_spec E I' path l J.path hpath (parent_held E I' hin)) ?_
      intro b1 hb1
      cases b1 with
      | true =>
        simp only [↓reduceIte]
        refine hkeep false heap ?_ hg0
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, -, -, hns, -⟩
        exact hns (hb1.mp rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hns : ¬ SealedOne c J.path l.val := fun h => absurd (hb1.mpr h) (by simp)
        refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label l)
          (g := .label l.val) E.hw hroom hpath hl) ?_
        rintro ⟨key, heap1⟩ ⟨hg1, hkey⟩
        have hext1 := hg1.1
        have hwf1 := hg1.2.1
        simp only [uncurry]
        refine spec_bind (member_without_fallback_spec E.agree d l) ?_
        intro b2 hb2
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine hkeep false heap1 ?_ hg1
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨d', hrun, -, -, hnf, -⟩
          rw [hdet d' hrun] at hnf
          exact absurd (hb2.mpr hnf) (by simp)
        | true =>
          simp only [↓reduceIte]
          have hnf := hb2.mp rfl
          have hall : ∀ (b : Bool), (b = true ↔ (Segment.position 0 ∈ J.path ∨
              c.req (J.path ++ [.label l.val]) = none)) → (b = true ↔ Decides c J.path l.val) := by
            intro b h
            rw [h]
            constructor
            · intro hor
              exact ⟨d.val, hsite, hmay, hns, hnf, hor⟩
            · rintro ⟨-, -, -, -, -, hor⟩
              exact hor
          by_cases hz : pf.zero = true
          · simp only [hz, ↓reduceIte]
            exact hkeep true heap1 (hall true (iff_of_true rfl (.inl (hf.zero.mp hz)))) hg1
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            have hz' : Segment.position 0 ∉ J.path := fun h => hz (hf.zero.mpr h)
            have hreq : RequestRep heap1 W.ctx.request c.req := gv_requestRep_ext hext1 E.req
            refine spec_bind (given_request_lookup hwf1 hreq hkey) ?_
            intro o ho
            refine hkeep _ heap1 (hall _ ?_) hg1
            rcases ho with ⟨rfl, hnone⟩ | ⟨v, x, rfl, -, hsome⟩
            · simp only [core.option.Option.is_none, Option.isNone_none]
              exact iff_of_true trivial (.inr hnone)
            · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
                false_iff, not_or]
              exact ⟨hz', by rw [hsome]; simp⟩

end Lemma.Link.WorldSupplies
