module
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext
public import Proofs.Steps.GivenPath
public import Proofs.Steps.GivenRequest
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenAt

/-! Package F2-C1: `classify` (Lean `PathMade`, `PathPending`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- What the table of nodes says about an expression that is a `given` without a fallback. -/
theorem gvc_given_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) :
    (∀ u, nodes[i]? = some (.Given u none) → e = .given u.val none) ∧
      (∀ l, e = .given l none → ∃ u, nodes[i]? = some (.Given u none) ∧ u.val = l) ∧
      ∃ n, nodes[i]? = some n := by
  cases h <;> simp_all [NatRep]

theorem gv_may_yet (hSite : GvSite) (hSealed : GvSealed)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {before label : Usize} {k : Key}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap.cells.val before.val k) :
    eval.given.may_yet_be_given ctx heap before label ⦃ r =>
      (r = true ↔ ∃ d D m, c.evidence.site k = some d ∧ c.prog.definitions[d]? = some D ∧
        D.member label.val = some m ∧ m.expr = .given label.val none ∧
        ¬ c.evidence.Sealed k label.val) ⦄ := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  unfold eval.given.may_yet_be_given
  have hs := hSite ctx heap c L memo es before k hE' hq
  step with hs as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    rw [ho]; simp
  | some d =>
    simp only at ho
    have hmem := given_member hP d label
    step with hmem as ⟨o1, ho1⟩
    cases hD : c.prog.definitions[d.val]? with
    | none =>
      rw [hD] at ho1
      subst ho1
      simp only [spec_ok]
      simp only [Bool.false_eq_true, false_iff, not_exists]
      rintro x D' m' ⟨hx, hD', -⟩
      rw [ho] at hx
      obtain rfl := Option.some.inj hx
      rw [hD] at hD'
      exact absurd hD' (by simp)
    | some D =>
      rw [hD] at ho1
      simp only at ho1
      cases hm : D.member label.val with
      | none =>
        rw [hm] at ho1
        subst ho1
        simp only [spec_ok]
        simp only [Bool.false_eq_true, false_iff, not_exists]
        rintro x D' m' ⟨hx, hD', hm', -⟩
        rw [ho] at hx
        obtain rfl := Option.some.inj hx
        rw [hD] at hD'
        obtain rfl := Option.some.inj hD'
        rw [hm] at hm'
        exact absurd hm' (by simp)
      | some md =>
        rw [hm] at ho1
        obtain ⟨m, rfl, hmr⟩ := ho1
        have hex := hmr.2.2.2
        obtain ⟨hf1, hf2, n, hn⟩ := gvc_given_node hex
        have hidx : ctx.program.exprs.nodes.index_usize m.expr = ok n := by
          simp [alloc.vec.Vec.index_usize, hn]
        simp only [hidx, bind_ok]
        have hsite : ∀ d' , c.evidence.site k = some d' → d' = d.val := by
          intro d' h; rw [ho] at h; exact (Option.some.inj h).symm
        have hnot : ¬ (∃ d' D' m', c.evidence.site k = some d' ∧ c.prog.definitions[d']? = some D' ∧
            D'.member label.val = some m' ∧ m'.expr = .given label.val none ∧
            ¬ c.evidence.Sealed k label.val) → True := fun _ => trivial
        have hdecide : (∃ d' D' m', c.evidence.site k = some d' ∧ c.prog.definitions[d']? = some D' ∧
            D'.member label.val = some m' ∧ m'.expr = .given label.val none ∧
            ¬ c.evidence.Sealed k label.val) ↔ (md.expr = .given label.val none ∧
              ¬ c.evidence.Sealed k label.val) := by
          constructor
          · rintro ⟨d', D', m', hs', hD', hm', hx, hns⟩
            have := hsite d' hs'
            subst this
            rw [hD] at hD'
            obtain rfl := Option.some.inj hD'
            rw [hm] at hm'
            obtain rfl := Option.some.inj hm'
            exact ⟨hx, hns⟩
          · rintro ⟨hx, hns⟩
            exact ⟨d.val, D, md, ho, hD, hm, hx, hns⟩
        rw [hdecide]
        by_cases hg : ∃ u, n = .Given u none
        · obtain ⟨u, rfl⟩ := hg
          have hmd := hf1 u hn
          by_cases hu : u = label
          · subst hu
            simp only [↓reduceIte]
            have hsl := hSealed ctx heap c L memo es before u k hE' hq
            step with hsl as ⟨b, hb⟩
            simp [hmd]
            rw [Bool.eq_false_iff]
            exact not_congr hb
          · simp only [hu, ↓reduceIte, spec_ok]
            constructor
            · intro h; exact absurd h (by simp)
            · rintro ⟨hx, -⟩
              rw [hmd] at hx
              have : u.val = label.val := by simpa using hx
              exact absurd (UScalar.eq_of_val_eq this) hu
        · have hno : ¬ md.expr = .given label.val none := by
            intro hx
            obtain ⟨u, hu, -⟩ := hf2 _ hx
            rw [hn] at hu
            exact hg ⟨u, Option.some.inj hu⟩
          cases n with
          | Given u o =>
            cases o with
            | none => exact absurd ⟨u, rfl⟩ hg
            | some j =>
              simp only [spec_ok]
              simp [hno]
          | _ =>
            simp only [spec_ok]
            simp [hno]

/-! ## Paths of the heap -/

theorem gvc_segRep_inj {s s' : eval.heap.Seg} {g : Segment} (h : SegRep s g) (h' : SegRep s' g) :
    s = s' := by
  cases s <;> cases s' <;> cases g <;> simp_all [SegRep, NatRep] <;>
    exact UScalar.eq_of_val_eq (by omega)

/-- Every prefix of the key of a cell is the key of a cell. -/
theorem gvc_prefix {cells : List eval.heap.Cell} {q : Nat} {k : Key} (h : PathRep cells q k) :
    ∀ i, i ≤ k.length → ∃ id, PathRep cells id (k.take i) := by
  induction h with
  | @nil i hc => intro j hj; exact ⟨i, by simpa using PathRep.nil hc⟩
  | @push i p s k' g hc hp hs ih =>
    intro j hj
    by_cases hjl : j ≤ k'.length
    · obtain ⟨id, hid⟩ := ih j hjl
      exact ⟨id, by rwa [List.take_append_of_le_length hjl]⟩
    · refine ⟨i, ?_⟩
      have : j = (k' ++ [g]).length := by simp at hj ⊢; omega
      rw [this, List.take_length]
      exact PathRep.push hc hp hs

theorem gvc_push_inv {cells : List eval.heap.Cell} {id : Nat} {k' : Key} {g : Segment}
    (h : PathRep cells id (k' ++ [g])) :
    ∃ (p : Usize) (s : eval.heap.Seg), cells[id]? = some (.PathPush p s) ∧
      PathRep cells p.val k' ∧ SegRep s g := by
  generalize hk : k' ++ [g] = kk at h
  cases h with
  | nil _ => simp at hk
  | @push i p s k'' g' hc hp hs =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hk.symm (by simp)
    have : g' = g := by simpa using h2
    subst this
    exact ⟨p, s, hc, hp, hs⟩

/-- The cell of the next part of the key of a cell exists, and `path_push` finds it. -/
theorem gvc_push {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    {q cur : Usize} {k : Key} {i : Nat} {s : eval.heap.Seg}
    (hq : PathRep heap.cells.val q.val k) (hc : PathRep heap.cells.val cur.val (k.take i))
    (hi : i < k.length) (hs : SegRep s k[i]) :
    ∃ id, eval.cells.path_push heap cur s = .ok (id, heap) ∧
      PathRep heap.cells.val id.val (k.take (i + 1)) := by
  have htk : k.take (i + 1) = k.take i ++ [k[i]] := by
    rw [List.take_add_one]; simp [hi]
  obtain ⟨id0, h0⟩ := gvc_prefix hq (i + 1) (by omega)
  rw [htk] at h0
  obtain ⟨p, s', hcell, hp, hs'⟩ := gvc_push_inv h0
  have hpc : p = cur := UScalar.eq_of_val_eq (given_pathRep_inj hw hp hc)
  have hss : s' = s := gvc_segRep_inj hs' hs
  subst hpc; subst hss
  obtain ⟨id, heap', hpp, -, -, -, hrep, hfound⟩ := gv_path_push hI hw hr hc hs
  have := hfound ⟨id0, hcell⟩
  subst this
  exact ⟨id, hpp, by rw [htk]; exact hrep⟩


/-! ## The rows that the request makes, part by part -/

/-- Every row of `k` whose list is at an index below `i` is made by the request. -/
def GcMade (c : Ctx) (k : Key) (i : Nat) : Prop :=
  ∀ q' l j rest, k = q' ++ [.label l, .position j] ++ rest → q'.length < i →
    ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

theorem gvc_decomp {k q' rest : Key} {l j : Nat} (h : k = q' ++ [.label l, .position j] ++ rest) :
    k[q'.length]? = some (.label l) ∧ k[q'.length + 1]? = some (.position j) := by
  subst h
  constructor
  · rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp
  · rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp

theorem gvc_split {k : Key} {i : Nat} {a b : Segment} (ha : k[i]? = some a)
    (hb : k[i + 1]? = some b) : k = k.take i ++ [a, b] ++ k.drop (i + 2) := by
  have h1 : i < k.length := (List.getElem?_eq_some_iff.mp ha).1
  have h2 : i + 1 < k.length := (List.getElem?_eq_some_iff.mp hb).1
  have e1 : k[i] = a := (List.getElem?_eq_some_iff.mp ha).2
  have e2 : k[i + 1] = b := (List.getElem?_eq_some_iff.mp hb).2
  have d1 := List.drop_eq_getElem_cons h1
  have d2 := List.drop_eq_getElem_cons h2
  rw [d2] at d1
  conv_lhs => rw [← List.take_append_drop i k, d1]
  simp [e1, e2]

theorem gvc_made_final {c : Ctx} {k : Key} (h : GcMade c k k.length) : c.PathMade k := by
  intro q' l j rest hk
  apply h q' l j rest hk
  have := congrArg List.length hk
  simp at this
  omega

theorem gvc_made_take {c : Ctx} {k : Key} {i : Nat} (h : GcMade c k i) : c.PathMade (k.take i) := by
  intro q' l j rest hk
  apply h q' l j (rest ++ k.drop i)
  · conv_lhs => rw [← List.take_append_drop i k, hk]
    simp
  · have := congrArg List.length hk
    simp at this
    omega

theorem gvc_made_succ {c : Ctx} {k : Key} {i : Nat} (h : GcMade c k i)
    (h' : ∀ q' l j rest, k = q' ++ [.label l, .position j] ++ rest → q'.length = i →
      ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) : GcMade c k (i + 1) := by
  intro q' l j rest hk hlt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
  · exact h q' l j rest hk h1
  · exact h' q' l j rest hk h1

/-- A path with no pair at the index `i` keeps the made rows. -/
theorem gvc_made_nopair {c : Ctx} {k : Key} {i : Nat} (h : GcMade c k i)
    (h' : ∀ l j, ¬ (k[i]? = some (.label l) ∧ k[i + 1]? = some (.position j))) :
    GcMade c k (i + 1) := by
  apply gvc_made_succ h
  intro q' l j rest hk hl
  obtain ⟨e1, e2⟩ := gvc_decomp hk
  rw [hl] at e1 e2
  exact absurd ⟨e1, e2⟩ (h' l j)

/-- The first row that the request does not make is the only decomposition of the key that
`PathPending` can use. -/
theorem gvc_wrong {c : Ctx} {k pre rest0 : Key} {i l j : Nat}
    (hk : k = pre ++ [.label l, .position j] ++ rest0) (hpre : pre.length = i)
    (hm : GcMade c k i) (hfail : ¬ ∃ n, c.req (pre ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n)
    (hnp : ¬ (c.req (pre ++ [.label l]) = none ∧ ∃ d D m, c.evidence.site pre = some d ∧
      c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l none ∧
      ¬ c.evidence.Sealed pre l)) : ¬ (c.PathMade k ∨ c.PathPending k) := by
  rintro (hmade | ⟨q'', l'', j'', rest'', d, D, m, hdec, hmade'', hreq'', hsite, hD, hmm, hx, hns⟩)
  · exact hfail (hmade pre l j rest0 hk)
  · have hk2 : pre ++ ([.label l, .position j] ++ rest0) =
        q'' ++ ([.label l'', .position j''] ++ rest'') := by
      rw [← List.append_assoc, ← List.append_assoc, ← hk, hdec]
    rcases List.append_eq_append_iff.mp hk2 with ⟨a', hq, hb⟩ | ⟨c', hpc, hd⟩
    · rcases a' with _ | ⟨x, a''⟩
      · simp only [List.append_nil] at hq
        subst hq
        have hl : l = l'' := by simp at hb; exact hb.1
        subst hl
        exact hnp ⟨hreq'', d, D, m, by simpa using hsite, hD, hmm, hx, hns⟩
      · simp at hq hb
        obtain ⟨rfl, hb2⟩ := hb
        rcases a'' with _ | ⟨y, a3⟩
        · simp at hb2
        · simp at hb2
          obtain ⟨rfl, hb3⟩ := hb2
          have := hmade'' pre l j a3 (by rw [hq]; simp)
          exact hfail this
    · rcases c' with _ | ⟨x, c''⟩
      · simp only [List.append_nil] at hpc
        subst hpc
        have hl : l = l'' := by simp at hd; exact hd.1.symm
        subst hl
        exact hnp ⟨hreq'', d, D, m, by simpa using hsite, hD, hmm, hx, hns⟩
      · have hlen : q''.length < i := by
          rw [← hpre, hpc]; simp
        obtain ⟨n, hn, -⟩ := hm q'' l'' j'' rest'' hdec hlen
        rw [hreq''] at hn
        simp at hn

/-! ## The loop of `classify` -/

/-- What the loop of `classify` keeps at the index `i`: the context and the heap are the same, the
path stands for the first `i` parts of the key, and the rows before are made. -/
structure ClInv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (k : Key)
    (segs : alloc.vec.Vec eval.heap.Seg)
    (st : eval.context.Ctx × eval.heap.Heap × Usize × Usize) : Prop where
  ctx_eq : st.1 = ctx
  heap_eq : st.2.1 = heap
  le : st.2.2.2.val ≤ segs.val.length
  cur : PathRep heap.cells.val st.2.2.1.val (k.take st.2.2.2.val)
  made : GcMade c k st.2.2.2.val

/-- What `classify` ends with. -/
def ClPost (heap : eval.heap.Heap) (c : Ctx) (k : Key)
    (r : eval.given.PathClass × eval.heap.Heap) : Prop :=
  r.2 = heap ∧ ClassRep c heap.cells.val r.1 k

theorem gvc_adv {nodes : List ir.program.Node} (hI : GvInternAt nodes) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {k : Key} {segs : alloc.vec.Vec eval.heap.Seg}
    {q : Usize} (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hq : PathRep heap.cells.val q.val k) (hsegs : List.Forall₂ SegRep segs.val k)
    {cur i : Usize} (hlt : i.val < segs.val.length)
    (hc : PathRep heap.cells.val cur.val (k.take i.val)) {s : eval.heap.Seg}
    (hs : segs.val[i.val]? = some s) {j : Usize} (hj : j.val = i.val + 1)
    (hm : GcMade c k (i.val + 1)) :
    ∃ id, eval.cells.path_push heap cur s = .ok (id, heap) ∧
      ClInv ctx heap c k segs (ctx, heap, id, j) := by
  have h1 := given_forall₂_getElem? hsegs i.val
  rw [hs] at h1
  have hk : i.val < k.length := by have := hsegs.length_eq; omega
  have hgk : k[i.val]? = some k[i.val] := List.getElem?_eq_getElem hk
  rw [hgk] at h1
  obtain ⟨id, hpp, hrep⟩ := gvc_push hI hw hr hq hc hk h1
  refine ⟨id, hpp, rfl, rfl, ?_, ?_, ?_⟩
  · show j.val ≤ _; omega
  · show PathRep _ id.val (k.take j.val); rw [hj]; exact hrep
  · rw [hj]; exact hm

theorem gvc_cont {α β : Type} {x : α} {post : ControlFlow α β → Prop} (h : post (.cont x)) :
    (ok (ControlFlow.cont x) : Result (ControlFlow α β)) ⦃ r => post r ⦄ := by
  simpa [spec_ok] using h

theorem gvc_done {α β : Type} {x : β} {post : ControlFlow α β → Prop} (h : post (.done x)) :
    (ok (ControlFlow.done x) : Result (ControlFlow α β)) ⦃ r => post r ⦄ := by
  simpa [spec_ok] using h

theorem gvc_take_succ {k : Key} {i : Nat} {g : Segment} (h : k[i]? = some g) :
    k.take (i + 1) = k.take i ++ [g] := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have he := (List.getElem?_eq_some_iff.mp h).2
  rw [List.take_add_one]; simp [hi, he]

theorem gvc_reqval {vals : List eval.request.ReqVal} {cells : List eval.heap.Cell} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals cells i x) :
    (∃ (n : Usize) (nl : Nat), vals[i]? = some (.Rows n) ∧ NatRep n nl ∧ x = .rows nl) ∨
      ((∀ n, vals[i]? ≠ some (.Rows n)) ∧ (∀ nl, x ≠ .rows nl) ∧ ∃ rv, vals[i]? = some rv) := by
  cases h <;> simp_all

theorem gvc_inc (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ i2 : Usize, i + 1#usize = ok i2 ∧ i2.val = i.val + 1 := by
  have : (i + 1#usize) ⦃ r => r.val = i.val + 1 ⦄ := by
    step as ⟨i2, hi2⟩
    simpa using hi2
  exact gv_spec_ok this

theorem gvc_body (hSite : GvSite) (hSealed : GvSealed)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap.cells.val q.val k)
    (hsegs : List.Forall₂ SegRep segs.val k) (hr : heap.cells.val.length < Usize.max)
    (heap1 : eval.heap.Heap) (ctx1 : eval.context.Ctx) (cur i : Usize)
    (hinv : ClInv ctx heap c k segs (ctx1, heap1, cur, i)) :
    eval.given.classify_loop.body segs ctx1 heap1 cur i ⦃ r =>
      match r with
      | .done y => ClPost heap c k y
      | .cont st' => ClInv ctx heap c k segs st' ∧
          segs.val.length - st'.2.2.2.val < segs.val.length - i.val ⦄ := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP
  obtain ⟨hce, hhe, hle, hcur, hmade⟩ := hinv
  simp only at hce hhe hle hcur hmade
  subst hce; subst hhe
  unfold eval.given.classify_loop.body
  by_cases hlt : i.val < segs.val.length
  · have hcmp : i < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
    simp only [hcmp, ↓reduceIte]
    have hs0 := given_forall₂_getElem? hsegs i.val
    cases hs : segs.val[i.val]? with
    | none => rw [hs] at hs0; have := (List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩ : segs.val[i.val]? = _); simp_all
    | some s =>
      rw [gv_index_ok hs]
      simp only [bind_ok]
      have hi1 : i.val + 1 ≤ Usize.max := by have := segs.property; omega
      rw [hs] at hs0
      have hnp : ∀ g, k[i.val]? = some g → (∀ l, g ≠ .label l) → GcMade c k (i.val + 1) := by
        intro g hg hn
        exact gvc_made_nopair hmade (by
          rintro l j ⟨h1, -⟩
          rw [hg] at h1
          exact hn l (Option.some.inj h1))
      cases s with
      | Application u =>
        cases hk : k[i.val]? with
        | none => rw [hk] at hs0; simp at hs0
        | some g =>
          rw [hk] at hs0
          have hm := hnp g hk (by
            intro l; cases g <;> simp_all [SegRep])
          obtain ⟨i2, hi2, hi2v⟩ := gvc_inc i hi1
          obtain ⟨id, hpp, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
          simp only [hpp, hi2, bind_ok]
          exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
      | Position u =>
        cases hk : k[i.val]? with
        | none => rw [hk] at hs0; simp at hs0
        | some g =>
          rw [hk] at hs0
          have hm := hnp g hk (by
            intro l; cases g <;> simp_all [SegRep])
          obtain ⟨i2, hi2, hi2v⟩ := gvc_inc i hi1
          obtain ⟨id, hpp, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
          simp only [hpp, hi2, bind_ok]
          exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
      | Label u =>
        cases hk : k[i.val]? with
        | none => rw [hk] at hs0; simp at hs0
        | some g =>
          rw [hk] at hs0
          cases g with
          | application _ => simp [SegRep] at hs0
          | position _ => simp [SegRep] at hs0
          | label l =>
            have hul : u.val = l := (by simpa [SegRep, NatRep] using hs0 : _ ∧ _).1
            have hnr : NatRep u l := hs0
            subst hul
            obtain ⟨i2, hi2, hi2v⟩ := gvc_inc i hi1
            simp only [hi2, bind_ok]
            by_cases hlt2 : i2.val < segs.val.length
            · have hcmp2 : i2 < alloc.vec.Vec.len segs := by simp [alloc.vec.Vec.len]; scalar_tac
              simp only [hcmp2, ↓reduceIte]
              have hs1 : ∃ s1, segs.val[i2.val]? = some s1 :=
                ⟨_, List.getElem?_eq_getElem hlt2⟩
              obtain ⟨s1, hs1⟩ := hs1
              rw [gv_index_ok hs1]
              simp only [bind_ok]
              have hs10 := given_forall₂_getElem? hsegs i2.val
              rw [hs1] at hs10
              cases hk1 : k[i2.val]? with
              | none => rw [hk1] at hs10; simp at hs10
              | some g1 =>
                rw [hk1] at hs10
                have hk1' : k[i.val + 1]? = some g1 := by rw [← hi2v]; exact hk1
                cases s1 with
                | Label _ =>
                  have hm := gvc_made_nopair hmade (by
                    rintro l' j' ⟨-, h2⟩
                    rw [hk1'] at h2
                    have := Option.some.inj h2
                    subst this
                    simp [SegRep] at hs10)
                  obtain ⟨id, hpp, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
                  simp only [hpp, bind_ok]
                  exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
                | Application _ =>
                  have hm := gvc_made_nopair hmade (by
                    rintro l' j' ⟨-, h2⟩
                    rw [hk1'] at h2
                    have := Option.some.inj h2
                    subst this
                    simp [SegRep] at hs10)
                  obtain ⟨id, hpp, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
                  simp only [hpp, bind_ok]
                  exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
                | Position uj =>
                  obtain ⟨j, rfl, huj⟩ : ∃ j, g1 = .position j ∧ uj.val = j := by
                    cases g1 <;> simp_all [SegRep, NatRep]
                  have hik : i.val < k.length := (List.getElem?_eq_some_iff.mp hk).1
                  have hs' : SegRep (eval.heap.Seg.Label u) k[i.val] := by
                    have := (List.getElem?_eq_some_iff.mp hk).2
                    rw [this]; exact hs0
                  obtain ⟨key, hpp, hkey⟩ := gvc_push hI hWH hr hq hcur hik hs'
                  have hkey' : PathRep heap1.cells.val key.val (k.take i.val ++ [.label u.val]) := by
                    rw [gvc_take_succ hk] at hkey; exact hkey
                  simp only [hpp, bind_ok]
                  have hlk := given_request_lookup hWH hReq hkey'
                  step with hlk as ⟨given, hgiven⟩
                  have hctx : ({ ctx1 with request := ctx1.request } : eval.context.Ctx) = ctx1 := rfl
                  have hdec : k = k.take i.val ++ [.label u.val, .position j] ++ k.drop (i.val + 2) :=
                    gvc_split hk (by rw [← hi2v]; exact hk1)
                  have hmpre := gvc_made_take hmade
                  have hpre : (k.take i.val).length = i.val := by simp; omega
                  have hmy := gv_may_yet hSite hSealed (label := u) hE' hcur
                  rcases hgiven with ⟨hg, hreq⟩ | ⟨v, x, hg, hx, hreq⟩
                  · subst hg
                    simp only [bind_ok]
                    show (do
                      let b1 ← eval.given.may_yet_be_given ctx1 heap1 cur u
                      if b1 = true then ok (ControlFlow.done (eval.given.PathClass.Pending cur u, heap1))
                      else ok (ControlFlow.done (eval.given.PathClass.Wrong, heap1)) :
                        Result (ControlFlow (eval.context.Ctx × eval.heap.Heap × Usize × Usize)
                          (eval.given.PathClass × eval.heap.Heap))) ⦃ _ ⦄
                    step with hmy as ⟨b1, hb1⟩
                    by_cases hb : b1 = true
                    · simp only [hb, ↓reduceIte]
                      apply gvc_done
                      refine ⟨rfl, k.take i.val, u.val, j, k.drop (i.val + 2), hcur, hnr, hdec, hmpre, hreq, ?_⟩
                      obtain ⟨d, D, m, h1, h2, h3, h4, h5⟩ := hb1.mp hb
                      exact ⟨_, _, _, _, d, D, m, hdec, hmpre, hreq, h1, h2, h3, h4, h5⟩
                    · have hb' : b1 = false := by simpa using hb
                      subst hb'
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      apply gvc_done
                      refine ⟨rfl, gvc_wrong hdec hpre hmade (by simp [hreq]) ?_⟩
                      rintro ⟨-, h⟩
                      exact absurd (hb1.mpr h) (by simp)
                  · subst hg
                    obtain ⟨hdone, hstate⟩ : True ∧ True := ⟨trivial, trivial⟩
                    rcases gvc_reqval hx with ⟨n, nl, hrv, hn, rfl⟩ | ⟨hne, hnr', rv, hrv⟩
                    · have hidx : ctx1.request.values.index_usize v = ok (.Rows n) := by
                        simp [alloc.vec.Vec.index_usize, hrv]
                      by_cases hjn : 1 ≤ j ∧ j ≤ nl
                      · have h1 : 1#usize ≤ uj := by show 1 ≤ uj.val; omega
                        have hd : decide (uj ≤ n) = true := by
                          have hn1 := hn.1
                          simp only [decide_eq_true_eq]
                          show uj.val ≤ n.val
                          omega
                        simp only [hidx, bind_ok]
                        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
                        simp only [bind_ok, hd]
                        have hm : GcMade c k (i.val + 1) := by
                          apply gvc_made_succ hmade
                          intro q' l' j' rest hk' hl'
                          obtain ⟨e1, e2⟩ := gvc_decomp hk'
                          rw [hl'] at e1 e2
                          rw [hk] at e1
                          rw [← hi2v, hk1] at e2
                          obtain rfl := Segment.label.inj (Option.some.inj e1)
                          obtain rfl := Segment.position.inj (Option.some.inj e2)
                          have hq' : q' = k.take i.val := by
                            rw [← hl']
                            conv_rhs => rw [hk']
                            simp
                          rw [hq']
                          exact ⟨nl, hreq, hjn⟩
                        obtain ⟨id, hpp2, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
                        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, hpp2]
                        exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
                      · have hw : ClPost heap1 c k (eval.given.PathClass.Wrong, heap1) := by
                          refine ⟨rfl, gvc_wrong hdec hpre hmade ?_ ?_⟩
                          · rintro ⟨n', hn', hj'⟩
                            rw [hreq] at hn'
                            have := Ir.ReqVal.rows.inj (Option.some.inj hn')
                            subst this
                            exact hjn hj'
                          · rintro ⟨h, -⟩
                            rw [hreq] at h
                            simp at h
                        by_cases hj1 : 1 ≤ j
                        · have h1 : 1#usize ≤ uj := by show 1 ≤ uj.val; omega
                          have hd : decide (uj ≤ n) = false := by
                            have hn1 := hn.1
                            simp only [decide_eq_false_iff_not]
                            show ¬ uj.val ≤ n.val
                            omega
                          simp only [hidx, bind_ok]
                          rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
                          simp only [bind_ok, hd]
                          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
                          show (ok (ControlFlow.done (eval.given.PathClass.Wrong, heap1)) :
                            Result (ControlFlow (eval.context.Ctx × eval.heap.Heap × Usize × Usize)
                              (eval.given.PathClass × eval.heap.Heap))) ⦃ _ ⦄
                          exact gvc_done hw
                        · have h1 : ¬ 1#usize ≤ uj := by show ¬ 1 ≤ uj.val; omega
                          simp only [hidx, bind_ok]
                          rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
                          simp only [bind_ok]
                          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
                          show (ok (ControlFlow.done (eval.given.PathClass.Wrong, heap1)) :
                            Result (ControlFlow (eval.context.Ctx × eval.heap.Heap × Usize × Usize)
                              (eval.given.PathClass × eval.heap.Heap))) ⦃ _ ⦄
                          exact gvc_done hw
                    · have hidx : ctx1.request.values.index_usize v = ok rv := by
                        simp [alloc.vec.Vec.index_usize, hrv]
                      have hw : ClPost heap1 c k (eval.given.PathClass.Wrong, heap1) := by
                        refine ⟨rfl, gvc_wrong hdec hpre hmade ?_ ?_⟩
                        · rintro ⟨n', hn', -⟩
                          rw [hreq] at hn'
                          exact hnr' n' (Option.some.inj hn')
                        · rintro ⟨h, -⟩
                          rw [hreq] at h
                          simp at h
                      cases rv with
                      | Rows n => exact absurd hrv (hne n)
                      | _ =>
                        simp only [hidx, bind_ok]
                        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.isNone_some]
                        show (ok (ControlFlow.done (eval.given.PathClass.Wrong, heap1)) :
                          Result (ControlFlow (eval.context.Ctx × eval.heap.Heap × Usize × Usize)
                            (eval.given.PathClass × eval.heap.Heap))) ⦃ _ ⦄
                        exact gvc_done hw
            · have hcmp2 : ¬ (i2 < alloc.vec.Vec.len segs) := by
                simp [alloc.vec.Vec.len]; scalar_tac
              simp only [hcmp2, ↓reduceIte]
              have hm := gvc_made_nopair hmade (by
                rintro l' j' ⟨-, h2⟩
                have := (List.getElem?_eq_some_iff.mp h2).1
                have := hsegs.length_eq
                omega)
              obtain ⟨id, hpp, hinv'⟩ := gvc_adv (ctx := ctx1) hI hWH hr hq hsegs hlt hcur hs hi2v hm
              simp only [hpp, bind_ok]
              exact gvc_cont ⟨hinv', by show segs.val.length - i2.val < segs.val.length - i.val; omega⟩
  · have hcmp : ¬ (i < alloc.vec.Vec.len segs) := by simp [alloc.vec.Vec.len]; scalar_tac
    simp only [hcmp, ↓reduceIte]
    apply gvc_done
    refine ⟨rfl, ?_⟩
    have hi : i.val = k.length := by have := hsegs.length_eq; omega
    show c.PathMade k
    rw [hi] at hmade
    exact gvc_made_final hmade

theorem gvc_loop (hSite : GvSite) (hSealed : GvSealed)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    {segs : alloc.vec.Vec eval.heap.Seg}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap.cells.val q.val k)
    (hsegs : List.Forall₂ SegRep segs.val k) (hr : heap.cells.val.length < Usize.max)
    (cur i : Usize) (hinv : ClInv ctx heap c k segs (ctx, heap, cur, i)) :
    eval.given.classify_loop ctx heap segs cur i ⦃ r => ClPost heap c k r ⦄ := by
  unfold eval.given.classify_loop
  apply loop.spec_decr_nat
    (measure := fun (st : eval.context.Ctx × eval.heap.Heap × Usize × Usize) =>
      segs.val.length - st.2.2.2.val)
    (inv := fun st => ClInv ctx heap c k segs st)
  · rintro ⟨ctx1, heap1, cur1, i1⟩ hinv1
    dsimp only
    refine spec_mono (gvc_body hSite hSealed hE hq hsegs hr heap1 ctx1 cur1 i1 hinv1) ?_
    intro r hr
    cases r <;> exact hr
  · exact hinv

/-- `classify` of the path of a key says which of `PathMade`, `PathPending` or neither it is. -/
theorem helper_classify_proof (hSite : GvSite) (hSealed : GvSealed) : Helper.classify := by
  intro ctx heap c L memo es q k hE hq hroom
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  unfold eval.given.classify
  have hs := gvPathSegments_proof _ heap q k hWH hq
  obtain ⟨segs, hseq, hsegs⟩ := gv_spec_ok hs
  rw [hseq]
  simp only [bind_ok]
  have hr : heap.cells.val.length < Usize.max := by omega
  have hinv : ClInv ctx heap c k segs (ctx, heap, 0#usize, 0#usize) :=
    ⟨rfl, rfl, by simp, by simpa using PathRep.nil hWH.1, fun _ _ _ _ _ h => absurd h (by simp)⟩
  have hl := gvc_loop hSite hSealed hE' hq hsegs hr 0#usize 0#usize hinv
  obtain ⟨⟨cls, heap'⟩, hrun, hpost⟩ := gv_spec_ok hl
  obtain ⟨rfl, hcls⟩ := hpost
  exact ⟨cls, heap', hrun, List.prefix_refl _, hWH, hcls⟩

end Lemma.Link
