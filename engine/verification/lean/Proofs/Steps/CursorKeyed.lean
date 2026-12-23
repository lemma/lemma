module
public import Proofs.Steps.CursorFind
public import Proofs.Steps.StepKeyedLoop

/-! `unique` and `index`. The first pass reads the elements one at a time
from the cursor, up to the first that needs a place; an element that needs none leaves the heap as
it is (`ElemReadPost`). A pass from 0 that needs a place at the element `k` has read every element
before `k` in full (`keyed_trace`); in a memo with more entries these elements are read in full again,
with the heap kept (`keyed_replay`), so the rule stepped with the cursor `k` gives what it gives with
the cursor 0 (`keyed_cursor`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-- The members of a key read in full in a memo are read in full, alike, in a memo with more
outcomes. -/
theorem keyScan_mono {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    (kp : Nat → Option Place) :
    ∀ (ls : List Nat) (rs : List Place) (os : List Outcome),
      keyScan M kp ls = .done rs os → keyScan M' kp ls = .done rs os := by
  intro ls
  induction ls with
  | nil => intro rs os h; simpa [keyScan] using h
  | cons l ls ih =>
    intro rs os h
    simp only [keyScan] at h ⊢
    cases hk : kp l with
    | none => rw [hk] at h; cases h
    | some q =>
      rw [hk] at h
      simp only at h ⊢
      cases hq : M q with
      | none => rw [hq] at h; cases h
      | some o =>
        rw [hq] at h
        rw [hM q o hq]
        simp only
        cases hs : keyScan M kp ls with
        | need _ => rw [hs] at h; cases h
        | stuck => rw [hs] at h; cases h
        | done rs' os' =>
          rw [hs] at h
          rw [ih rs' os' hs]
          exact h

theorem afterForce_mono {c : Ctx} {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    (rt : List Place) (o : Outcome) (rs : List Place) (os : List Outcome)
    (h : afterForce c M rt o = .done rs os) : afterForce c M' rt o = .done rs os := by
  cases o with
  | violation S hS => simpa [afterForce] using h
  | val v =>
    cases v with
    | inst j =>
      simp only [afterForce] at h ⊢
      cases hD : c.prog.definitions[j.definition]? with
      | none => rw [hD] at h; cases h
      | some D =>
        rw [hD] at h
        simp only at h ⊢
        cases hs : keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
        | need _ => rw [hs] at h; cases h
        | stuck => rw [hs] at h; cases h
        | done ps oks =>
          rw [hs] at h
          rw [keyScan_mono hM _ D.key ps oks hs]
          exact h
    | _ => simp [afterForce] at h

/-- An element read in full in a memo is read in full, alike, in a memo with more outcomes. -/
theorem elemScan_mono {c : Ctx} {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    (t : Ir.Thunk) (rs : List Place) (os : List Outcome) (h : elemScan c M t = .done rs os) :
    elemScan c M' t = .done rs os := by
  cases t with
  | ready v => exact afterForce_mono hM [] (.val v) rs os h
  | pending e Φ =>
    simp only [elemScan] at h ⊢
    cases hq : M ⟨Φ, e⟩ with
    | none => rw [hq] at h; cases h
    | some o =>
      rw [hq] at h
      rw [hM _ o hq]
      exact afterForce_mono hM _ o rs os h

/-- The first pass of `unique` and `index` from the element `j`: when it needs a place at the
element `k`, every element from `j` to `k` is read in full in the memo. -/
theorem keyed_trace {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx}
    {memo0 : eval.outcome.Memo} {es0 : List Entry} (hE0 : StepEnv ctx heap0 c memo0 es0)
    (p : eval.outcome.Place) (v n : Usize) (x : Value)
    (ts : List Ir.Thunk) (hv : ValueRep ctx.program.exprs.nodes.val heap0 v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) :
    ∀ (d : Nat) (j : Usize), n.val - j.val = d → j.val ≤ n.val →
      ∀ q k h', eval.steps_lists.read_keys_loop directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap0 memo0 () p v n j =
          ok (.Ok (.Return (.Need q k)), h',()) →
        HeapExtends heap0 h' ∧ j.val ≤ k.val ∧ k.val < n.val ∧
          ∀ i (hi : i < ts.length), j.val ≤ i → i < k.val →
            ∃ rs os, elemScan c (Memo.ofEntries es0) ts[i] = .done rs os := by
  have hroom := listRoom_of_env hE0
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  intro d
  induction d with
  | zero =>
    intro j hd hj q k h' hr
    unfold eval.steps_lists.read_keys_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.read_keys_loop.body at hb
    have hnj : ¬ j < n := by
      intro hlt
      have : j.val < n.val := hlt
      omega
    obtain ⟨_,read,_⟩ := direct_one_read p
    simp only [hnj,↓reduceIte,read,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hb
    obtain ⟨⟨r,h1,⟨⟩⟩,_,hb⟩ := Lemma.Link.s1_bind_ok_inv hb
    cases r with
    | Err =>
      rcases hcase with ⟨_, rfl, -⟩ | rfl <;>
        simp [uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
    | Ok pair =>
      obtain ⟨reads,items⟩ := pair
      simp only [uncurry,bind_ok] at hb
      obtain ⟨⟨r,h2,⟨⟩⟩,_,hb⟩ := Lemma.Link.s1_bind_ok_inv hb
      cases r <;> (rcases hcase with ⟨_,rfl,-⟩ | rfl) <;>
        simp [uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
  | succ d ih =>
    intro j hd hj q k h' hr
    unfold eval.steps_lists.read_keys_loop at hr
    obtain ⟨st, hb, hcase⟩ := cursor_loop_ok _ _ _ hr
    unfold eval.steps_lists.read_keys_loop.body at hb
    have hjn : j < n := by
      show j.val < n.val
      omega
    have hjt : j.val < ts.length := by omega
    simp only [hjn, ↓reduceIte] at hb
    rcases element_read_char hE0 v j x ts hv hts hjt with ⟨-, e, hf⟩ | hs
    · rw [hf] at hb; simp at hb
    · obtain ⟨_,her,er,h1,rfl, hg1, hpost⟩ := spec_imp_exists hs
      simp only [her,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hb
      cases er with
      | Need q' =>
        rcases hcase with ⟨x', rfl, -⟩ | rfl
        · simp at hb
        · simp only [ok.injEq, done.injEq, Prod.mk.injEq,core.result.Result.Ok.injEq,
            eval.steps_lists.KeyInputs.Return.injEq,eval.outcome.Stepped.Need.injEq,and_true] at hb
          obtain ⟨⟨-, rfl⟩, rfl⟩ := hb
          exact ⟨hg1.1, le_rfl, hjn, fun i _ h1 h2 => by omega⟩
      | Got pl item =>
        cases hS : elemScan c (Memo.ofEntries es0) ts[j.val] with
        | need _ => rw [hS] at hpost; exact hpost.elim
        | stuck => rw [hS] at hpost; exact hpost.elim
        | done rs os =>
          rw [hS] at hpost
          obtain ⟨rfl, -⟩ := hpost
          obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
          simp only [hi, bind_ok] at hb
          rcases hcase with ⟨x', rfl, hloop⟩ | rfl
          · simp only [ok.injEq, cont.injEq] at hb
            subst hb
            obtain ⟨hext, h1k, h2k, h3k⟩ := ih i (by omega) (by omega) q k h' hloop
            refine ⟨hext, by omega, h2k, fun i' hi' hji' hik => ?_⟩
            rcases Nat.lt_or_ge i' (j.val + 1) with hlt | hge
            · have : i' = j.val := by omega
              subst this
              exact ⟨rs, os, hS⟩
            · exact h3k i' hi' (by omega) hik
          · simp at hb

/-- The first pass of `unique` and `index`, in a memo in which every element before `k` is read in
full: from 0 it gives what it gives from `k`. -/
theorem keyed_replay {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (p : eval.outcome.Place) (v n : Usize) (x : Value)
    (ts : List Ir.Thunk) (hv : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (k : Usize) (hk : k.val ≤ n.val)
    (hM : ∀ i (hi : i < ts.length), i < k.val →
      ∃ rs os, elemScan c (Memo.ofEntries es) ts[i] = .done rs os) :
    eval.steps_lists.read_keys_loop directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n 0#usize =
      eval.steps_lists.read_keys_loop directElement directApps directReads directItems
        ctx.program ctx.annotations ctx.tables ctx.request heap memo () p v n k := by
  have hroom := listRoom_of_env hE
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hv hts
  unfold eval.steps_lists.read_keys_loop
  apply cursor_loop_skip_usize _ (fun j => (heap, (), j)) k
  intro j hjk
  have hjt : j.val < ts.length := by omega
  have hjn : j < n := by
    show j.val < n.val
    omega
  obtain ⟨rs, os, hS⟩ := hM j.val hjt hjk
  simp only
  unfold eval.steps_lists.read_keys_loop.body
  simp only [hjn, ↓reduceIte]
  rcases element_read_char hE v j x ts hv hts hjt with ⟨hst, -⟩ | hs
  · rw [hS] at hst; cases hst
  · obtain ⟨_,her,er,h1,rfl, -, hpost⟩ := spec_imp_exists hs
    simp only [her,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [hS] at hpost
    cases er with
    | Need _ => exact hpost.elim
    | Got pl item =>
      obtain ⟨rfl, -⟩ := hpost
      obtain ⟨i, hi, hiv⟩ := usize_succ (k := j) (by have := hroom.slack; omega)
      exact ⟨i, hiv, by simp [hi]⟩

theorem keyed_cursor {ctx : eval.context.Ctx} {heap0 heap1 heap : eval.heap.Heap} {c : Ctx}
    {memo0 memo : eval.outcome.Memo} {es0 es : List Entry}
    (place : eval.outcome.Place) (l : Usize) (index : Bool)
    (Φ : Frame) (le : Expr) (q : eval.outcome.Place) (k : Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hl : ExprRep ctx.program.exprs.nodes.val l.val le)
    (hrun : eval.steps_lists.step_keyed ctx heap0 memo0 place l index 0#usize =
      ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps_lists.step_keyed ctx heap memo place l index k =
      eval.steps_lists.step_keyed ctx heap memo place l index 0#usize := by
  obtain ⟨hm0, -, -⟩ := Lemma.Link.Lists.stepEnv_parts hE0
  obtain ⟨hm, -, -⟩ := Lemma.Link.Lists.stepEnv_parts hE
  rw [step_keyed_eq] at hrun
  obtain ⟨⟨input,h1,⟨⟩⟩,hread,htail⟩ := Lemma.Link.s1_bind_ok_inv hrun
  have hstart : eval.steps_lists.read_keys directElement directApps directReads directItems
      ctx heap0 memo0 place l 0#usize () = ok (.Ok (.Return (.Need q k)),heap1,()) := by
    simp only [finishKeys,uncurry] at htail
    cases input with
    | Err => simp at htail
    | Ok ki =>
      cases ki with
      | Ready => cursor_not_need htail
      | Return =>
        simp only [ok.injEq,Prod.mk.injEq] at htail
        rw [htail.1,htail.2] at hread
        exact hread
  unfold eval.steps_lists.read_keys at hstart
  obtain ⟨⟨lr, h0'⟩, hlo, hrest⟩ := Lemma.Link.s1_bind_ok_inv hstart
  obtain ⟨hh0, hel⟩ := cursor_operand0 hE0 place.frame l Φ le hΦ hl _ hlo
  simp only at hh0
  subst hh0
  simp only [uncurry] at hrest
  cases lr with
  | Need p =>
    simp only [ok.injEq, Prod.mk.injEq, eval.outcome.Stepped.Need.injEq,
      core.result.Result.Ok.injEq,eval.steps_lists.KeyInputs.Return.injEq] at hrest
    rw [← hrest.1.2]
  | Pass p o =>
    obtain ⟨_,read,_⟩ := direct_one_read p
    simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at hrest
  | Elements p v n =>
    obtain ⟨x, ts, hM0, hx0, hts, hn⟩ := hel p v n rfl
    simp only at hrest
    obtain ⟨hext01, -, hkn, hall⟩ := keyed_trace hE0 p v n x ts hx0 hts hn _
      0#usize rfl (by simp) q k heap1 hrest
    have hext0 : HeapExtends h0' heap := heapExtends_trans hext01 hext
    have hMx := cursor_memo_ext hm0.1 hm.1 hext0 hpre _ _ hM0
    obtain ⟨p', v', n', hlo', hx', hn'⟩ := cursor_operand1 hE place.frame l Φ le
      (heapExtends_frame hext0 hΦ) hl x ts hMx hts
    unfold eval.steps_lists.step_keyed eval.steps_lists.read_keys
    rw [hlo']
    simp only [bind_ok, uncurry]
    rw [keyed_replay hE p' v' n' x ts hx' hts hn' k (by omega)
      (fun i hi hik => by
        obtain ⟨rs, os, hS⟩ := hall i hi (by simp) hik
        exact ⟨rs, os, elemScan_mono (cursor_memo_ext hm0.1 hm.1 hext0 hpre) _ rs os hS⟩)]

end Lemma.Link.Cursor
