module
public import Proofs.Machine.Reps

/-! Package M (the machine): what the rule of a place starts from is kept when the heap grows: the
representation of the request, the context, and the memo (`StepEnv`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem getElem?_of_prefix {cs cs' : List eval.heap.Cell} (hp : cs <+: cs') {i : Nat}
    (hi : i < cs.length) : cs'[i]? = cs[i]? := by
  obtain ⟨t, rfl⟩ := hp
  exact List.getElem?_append_left hi

/-- A key of an id of the old heap is a key of the old heap. -/
theorem pathRep_down {cs cs' : List eval.heap.Cell} (hp : cs <+: cs')
    (hw : ∀ (i : Nat) (c : eval.heap.Cell), cs[i]? = some c → ∀ j ∈ cellParts c, j < i)
    {i : Nat} {k : Key} (h : PathRep cs' i k) (hi : i < cs.length) : PathRep cs i k := by
  induction h with
  | nil h =>
    rw [getElem?_of_prefix hp hi] at h
    exact .nil h
  | @push i p s k g h hp' hs ih =>
    rw [getElem?_of_prefix hp hi] at h
    have hlt : p.val < i := hw i _ h p.val (by simp [cellParts])
    exact .push h (ih (by omega)) hs

theorem reqValRep_mono {vals : List eval.request.ReqVal} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {x : Ir.ReqVal} (h : ReqValRep vals cs i x) :
    ReqValRep vals cs' i x := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ReqValRep vals cs' i x)
    (motive_2 := fun a b _ => List.Forall₂ (ReqValRep vals cs') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool h
  · intro i r q h hv hq; exact .num h hv hq
  · intro i v ps h hp'; exact .text h hp'
  · intro i r v n fs h hv hq hf
    exact .amount h hv hq (hf.imp fun _ _ hx => ⟨pathMono hp hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)
  · intro i r u n h hv hq; exact .ratio h hv hq
  · intro i a b x y h hx hy ihx ihy; exact .range h ihx ihy
  · intro i v items h hi ih; exact .list h ih
  · intro i n nl h hn; exact .rows h hn
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2

theorem reqFactorFun {cs : List eval.heap.Cell} {f : eval.request.ReqFactor}
    {a b : Key × Nat × Nat × Int} (h : ReqFactorRep cs f a) (h' : ReqFactorRep cs f b) : a = b := by
  obtain ⟨hp, hm, hu, he⟩ := h
  obtain ⟨hp', hm', hu', he'⟩ := h'
  exact Prod.ext (pathFun hp _ hp') (Prod.ext (natRep_fun hm hm')
    (Prod.ext (natRep_fun hu hu') (intRep_fun he he')))

theorem reqValFun {vals : List eval.request.ReqVal} {cs : List eval.heap.Cell} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals cs i x) : ∀ y, ReqValRep vals cs i y → x = y := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ∀ y, ReqValRep vals cs i y → x = y)
    (motive_2 := fun a b _ => ∀ b', List.Forall₂ (ReqValRep vals cs) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'; rfl
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r q h hv hq y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' hv' hq' => rw [h] at h'; cases h'; rw [← hq, ← hq']
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i v ps h hp' y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' hp'' => rw [h] at h'; cases h'; rw [← hp', ← hp'']
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r v n fs h hv hq hf y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' hv' hq' hf' =>
      rw [h] at h'; cases h'
      rw [← hq, ← hq', forall₂_fun (R := ReqFactorRep cs) (fun _ _ _ hx hy => reqFactorFun hx hy) hf hf']
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r u n h hv hq y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' hv' hq' => rw [h] at h'; cases h'; rw [← hq, ← hq']
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i a b x y h hx hy ihx ihy z hz
    cases hz with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' hx' hy' => rw [h] at h'; cases h'; rw [ihx _ hx', ihy _ hy']
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i v items h hi ih y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' hi' => rw [h] at h'; cases h'; rw [ih _ hi']
    | rows h' => rw [h] at h'; cases h'
  · intro i n nl h hn y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' hn' => rw [h] at h'; cases h'; rw [natRep_fun hn hn']
  · intro b h'; cases h'; rfl
  · intro a b l1 l2 h1 h2 ih1 ih2 b' h'
    cases h' with
    | cons h1' h2' => rw [ih1 _ h1', ih2 _ h2']

/-- The request stands for the same keys when cells are added to the heap. -/
theorem requestRep_mono {cs cs' : List eval.heap.Cell} (hp : cs <+: cs')
    (hw : ∀ (i : Nat) (c : eval.heap.Cell), cs[i]? = some c → ∀ j ∈ cellParts c, j < i)
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (hr : RequestRep cs rq f)
    (hrq : WfRequest cs rq) : RequestRep cs' rq f := by
  refine ⟨fun e he => ?_, fun k x => ⟨fun hf => ?_, fun hex => ?_⟩⟩
  · obtain ⟨k, x, h1, h2⟩ := hr.1 e he
    exact ⟨k, x, pathMono hp h1, reqValRep_mono hp h2⟩
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := (hr.2 k x).mp hf
    refine ⟨i, e, hi, pathMono hp h1, ?_, reqValRep_mono hp h3⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (pathRep_down hp hw hpath (hrq.2 e' (List.mem_of_getElem? he')).1)
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := hex
    have hein : e ∈ rq.entries.val := List.mem_of_getElem? hi
    obtain ⟨k0, x0, hk0, hx0⟩ := hr.1 e hein
    have hkk : k0 = k := pathFun (pathMono hp hk0) _ h1
    subst hkk
    have hxx : x0 = x := reqValFun (reqValRep_mono hp hx0) _ h3
    subst hxx
    refine (hr.2 k0 x0).mpr ⟨i, e, hi, hk0, ?_, hx0⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (pathMono hp hpath)

theorem wfRequest_mono {cs cs' : List eval.heap.Cell} (hp : cs <+: cs')
    {rq : eval.request.Request} (h : WfRequest cs rq) : WfRequest cs' rq :=
  ⟨h.1, fun e he => ⟨lt_of_lt_of_le (h.2 e he).1 hp.length_le, (h.2 e he).2⟩⟩

/-- The context stands for the same context when cells are added to the heap. -/
theorem ctxRep_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    (hext : HeapExtends heap heap') (hw : WfCtx ctx heap) (h : CtxRep ctx heap c) :
    CtxRep ctx heap' c :=
  ⟨h.1, h.2.1, requestRep_mono hext hw.2.2.1.2.1 h.2.2 hw.2.2.2⟩

theorem wfCtx_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap')
    (hw' : WfHeap ctx.program.exprs.nodes.val heap'.cells.val) (hw : WfCtx ctx heap) :
    WfCtx ctx heap' :=
  ⟨hw.1, hw.2.1, hw', wfRequest_mono hext hw.2.2.2⟩

theorem memoRep_mono' {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {m : eval.outcome.Memo} {es : List Entry} (h : MemoRep nodes cs m es) :
    MemoRep nodes cs' m es :=
  h.imp fun _ _ hx => ⟨placeMono hp hx.1, outcomeMono hp hx.2.1, placesMono hp hx.2.2⟩

end Lemma.Machine
