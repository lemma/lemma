module
public import Proofs.Machine.ExplainStep
public import Proofs.Machine.Eval
public import Proofs.CommonRust
public import Proofs.Machine.VisitModel

/-! The walk of `explain_place` over the finished memo. It visits each entry
reached from the root once: `seen` holds the entries visited or on the stack, the stack holds the
indices still to visit, and each visit checks the room of the rule (`place_room`), steps the rule of
the entry (`explain_step`) and pushes the reads not seen yet (`walk_reads_spec`, `walk_spec`). Checked storage follows each visit. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine.OrderKeys

/-- What the walk works under: the memo of an answer for every place of the request, with the
facts of the answer that `explain_step` needs, and a work that holds the cells of the heap, the
paths that the request names and the cells of every entry. -/
structure WalkFix (named : NamedModel) (ctx : eval.context.Ctx) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (h0 : eval.heap.Heap) (W : Nat) : Prop where
  allE : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i
  db : ∀ e ∈ es, e.outcome.DimBounded
  num : NumsFit es
  has : ∀ e ∈ es, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u
  env : AnswerEnv ctx h0 c memo es
  work : WorkFor c es W
  room : h0.cells.val.length + c.requestPaths + (es.map (explCost c)).sum ≤ W

/-- The Rust place `p` is that of the entry `j` of the memo. -/
def RustAt (v : List eval.outcome.Entry) (p : eval.outcome.Place) (j : Nat) : Prop :=
  ∃ x, v[j]? = some x ∧ x.place = p

/-- `seen` holds the entries of the memo at the indices `X`, each once. -/
def SeenRep (v : List eval.outcome.Entry) (seen : eval.outcome.Memo) (X : List Nat) : Prop :=
  MemoIndexAgrees seen ∧ ∃ T : List Nat,
    List.Forall₂ (fun x j => v[j]? = some x) seen.entries.val T ∧ T.Nodup ∧ ∀ j, j ∈ T ↔ j ∈ X

/-- The state of the walk: the indices `D` visited and `S` on the stack (the bottom first), each
seen once, all below `n`; `seen` only pushes, so its index is `Doubled`. -/
def Walk (v : List eval.outcome.Entry) (n : Nat) (seen : eval.outcome.Memo)
    (stack : eval.stacks.PlaceStack) (D S : List Nat) : Prop :=
  SeenRep v seen (D ++ S) ∧ StackOk stack n ∧
    List.Forall₂ (fun p j => RustAt v p.place j) (stackOf stack) S ∧ (D ++ S).Nodup ∧
    (∀ j ∈ D ++ S, j < n) ∧ Lemma.Bytes.MemoDoubled seen

/-- The cost of the entry at an index. -/
noncomputable def costAt (c : Ctx) (es : List Entry) (k : Nat) : Nat :=
  (es[k]?.map (explCost c)).getD 0

theorem stackOf_length {s : eval.stacks.PlaceStack} {B : Nat} (hok : StackOk s B) :
    (stackOf s).length = s.top.val := by
  have := hok.1
  simp only [stackOf, List.length_take]
  omega

theorem seenRep_length {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X : List Nat}
    (h : SeenRep v seen X) (hX : X.Nodup) : seen.entries.val.length = X.length := by
  obtain ⟨-, T, hT, hTn, hTX⟩ := h
  rw [List.Forall₂.length_eq hT]
  exact ((List.perm_ext_iff_of_nodup hTn hX).mpr hTX).length_eq

theorem seen_found {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X : List Nat}
    (h : SeenRep v seen X) {r : eval.outcome.Place} {t : Usize}
    (hf : MemoSpec.IndexFinds seen r (some t)) : ∃ j ∈ X, RustAt v r j := by
  obtain ⟨-, T, hT, -, hTX⟩ := h
  obtain ⟨x, hx, hxr⟩ := hf
  obtain ⟨j, hj, hvj⟩ := Lemma.Ir.forall₂_getElem? hT hx
  exact ⟨j, (hTX j).mp (List.mem_of_getElem? hj), x, hvj, hxr⟩

theorem seen_none {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X : List Nat}
    (h : SeenRep v seen X) {r : eval.outcome.Place} (hf : MemoSpec.IndexFinds seen r none)
    {j : Nat} (hj : RustAt v r j) : j ∉ X := by
  intro hjX
  obtain ⟨-, T, hT, -, hTX⟩ := h
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp ((hTX j).mpr hjX)
  obtain ⟨y, hy, hvy⟩ := Lemma.Link.forall₂_getElem?' hT ht
  obtain ⟨x, hx, hxr⟩ := hj
  rw [hx] at hvy
  cases hvy
  exact hf t y hy hxr

theorem seen_push {v : List eval.outcome.Entry} {seen seen' : eval.outcome.Memo} {X : List Nat}
    (h : SeenRep v seen X) {j : Nat} {x : eval.outcome.Entry} (hx : v[j]? = some x)
    (hv : seen'.entries.val = seen.entries.val ++ [x]) (hix : MemoIndexAgrees seen')
    (hj : j ∉ X) : SeenRep v seen' (X ++ [j]) := by
  obtain ⟨-, T, hT, hTn, hTX⟩ := h
  refine ⟨hix, T ++ [j], ?_, ?_, ?_⟩
  · rw [hv]; exact List.rel_append hT (List.Forall₂.cons hx List.Forall₂.nil)
  · refine List.nodup_append.mpr ⟨hTn, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro hab
    subst hab
    exact hj ((hTX a).mp ha)
  · intro i
    simp only [List.mem_append, List.mem_singleton, hTX]

/-- The facts of the memo that the walk reads, on a heap that extends the first. -/
theorem walk_memo {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap : eval.heap.Heap} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W)
    (hext : HeapExtends h0 heap) :
    MemoRep c ctx.program.exprs.nodes.val heap memo es :=
  memoRep_mono' hext F.env.2.2.2.2.2.1

/-- The entry of the memo at an index stands for the entry of the answer at that index. -/
theorem walk_entry {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap : eval.heap.Heap} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W)
    (hext : HeapExtends h0 heap) {j : Nat} {p : eval.outcome.Place} (hj : RustAt memo.entries.val p j) :
    ∃ e, es[j]? = some e ∧ PlaceRep ctx.program.exprs.nodes.val heap p e.place ∧
      ∃ x, memo.entries.val[j]? = some x ∧ x.place = p ∧
        OutcomeRep ctx.program.exprs.nodes.val heap x.outcome e.outcome := by
  obtain ⟨x, hx, hxp⟩ := hj
  obtain ⟨e, he, hxe⟩ := Lemma.Ir.forall₂_getElem? (walk_memo F hext).1 hx
  exact ⟨e, he, hxp ▸ hxe.1, x, hx, hxp, hxe.2⟩

variable {S : Type} {ops : eval.stacks.WorkStack S}
    {ix : plan.typing.Slot S Usize}

/-- The visit of the reads of the entry `e`: every read gets an index seen, and those not seen
before go on the stack. -/
theorem walk_reads_spec {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap1 : eval.heap.Heap} {π : Place} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (model : VisitModel ops ix es W)
    (hsmall : es.length ≤ stepRoom)
    (hext : HeapExtends h0 heap1) (hw1 : WfHeap ctx.program.exprs.nodes.val heap1)
    {j : Nat} {e : Entry} (hj : es[j]? = some e) (hreach : Reached es π e.place)
    (rs : alloc.vec.Vec eval.outcome.Place)
    (hrs : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val e.reads)
    (D S0 : List Nat) (seen : eval.outcome.Memo) (stack : S) (active : model.work.live stack)
    (hWk0 : Walk memo.entries.val es.length seen (model.work.view stack) D S0) :
    eval.machine.schedule_reads ops memo seen stack (alloc.vec.Vec.deref rs) ⦃ r =>
      match r.1 with
      | .Err reason => model.blocked reason
      | .Ok _ => model.work.live r.2.2 ∧ ∃ N,
        Walk memo.entries.val es.length r.2.1 (model.work.view r.2.2) D (S0 ++ N) ∧
        (∀ ρ ∈ e.reads, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
        ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hm := walk_memo F hext
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm.1
  have hrl : rs.val.length = e.reads.length := List.Forall₂.length_eq hrs
  unfold eval.machine.schedule_reads eval.machine.schedule_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.outcome.Memo × S × Usize =>
      rs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rs.val.length ∧ model.work.live q.2.1 ∧ ∃ N,
      Walk memo.entries.val es.length q.1 (model.work.view q.2.1) D (S0 ++ N) ∧
      (∀ ρ ∈ e.reads.take q.2.2.val, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
      ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place)
  · rintro ⟨sn, st, k⟩ ⟨hk, live, N, hWk, hcov, hreachN⟩
    dsimp only at hk live hWk hcov hreachN ⊢
    unfold eval.machine.schedule_reads_loop.body
    have hlen : (Slice.len (alloc.vec.Vec.deref rs)).val = rs.val.length := by rw [Slice.len_val]; exact congrArg List.length (deref_val _)
    by_cases hlt : k < Slice.len (alloc.vec.Vec.deref rs)
    · have hlt' : k.val < rs.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨r, hrk⟩ : ∃ r, rs.val[k.val]? = some r := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨ρ, hρk, hr⟩ := Lemma.Ir.forall₂_getElem? hrs hrk
      have hρmem : ρ ∈ e.reads := List.mem_of_getElem? hρk
      have htake : e.reads.take (k.val + 1) = e.reads.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρk]; rfl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by have := rs.property; simp; omega)
      rw [slice_index_ok (v := alloc.vec.Vec.deref rs) (u := k) (x := r) (by rw [deref_val]; exact hrk), bind_ok]
      step with MemoSpec.index_of_spec sn r hWk.1.1 as ⟨o, ho⟩
      cases o with
      | some t =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
        refine (spec_ok (cont (sn, st, k1))).mpr ?_
        dsimp only
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        refine ⟨by omega, live, ⟨N, hWk, ?_, hreachN⟩, by omega⟩
        intro ρ' hρ'
        rw [hk1', htake, List.mem_append, List.mem_singleton] at hρ'
        rcases hρ' with hρ' | rfl
        · exact hcov ρ' hρ'
        · obtain ⟨i, hi, hiat⟩ := seen_found hWk.1 ho
          obtain ⟨e', he', hpe', -⟩ := walk_entry F hext hiat
          exact ⟨i, hi, e', he', placeFun hpe' (Lemma.Link.HeapSpec.heapExtends_place (HeapSpec.heapExtends_refl _) hr)⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        step with MemoSpec.index_of_spec { entries := memo.entries, slots := memo.slots } r
          F.env.2.2.2.2.2.1.2.2 as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          exfalso
          obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hj ρ hρmem
          obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he0)
          obtain ⟨x0, hx0, hx0e⟩ := Lemma.Link.forall₂_getElem?' hm.1 hi0
          have hpx : PlaceRep ctx.program.exprs.nodes.val heap1 x0.place ρ := he0p ▸ hx0e.1
          exact ho1 i0 x0 hx0 ((placeRep_eq_iff hw1 hn hpx hr).mpr rfl)
        | some j' =>
          obtain ⟨x', hx', hx'r⟩ := ho1
          have hat : RustAt memo.entries.val r j'.val := ⟨x', hx', hx'r⟩
          obtain ⟨e', he', hpe', -⟩ := walk_entry F hext hat
          have he'ρ : e'.place = ρ := placeFun hpe' hr
          have hjX := seen_none hWk.1 ho hat
          obtain ⟨hseen, hok, hstk, hnd, hbd, hdbl⟩ := hWk
          have hX : (D ++ (S0 ++ N) ++ [j'.val]).Nodup :=
            List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, by
              intro a ha b hb hab; simp only [List.mem_singleton] at hb; subst hb hab; exact hjX ha⟩
          have hj'l : j'.val < es.length := by
            rw [← hvl]; exact (List.getElem?_eq_some_iff.mp hx').1
          have hXl : (D ++ (S0 ++ N) ++ [j'.val]).length ≤ es.length := by
            refine Lemma.Link.HeapSpec.nodup_length_le_of_lt hX ?_
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hbd a ha
            · simp only [List.mem_singleton] at ha; subst ha; exact hj'l
          have hsl := seenRep_length hseen hnd
          have hstl := stackOf_length hok
          have hstl' := List.Forall₂.length_eq hstk
          simp only [List.length_append, List.length_singleton] at hXl hsl hstl'
          dsimp only
          rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx', bind_ok]
          refine spec_bind (model.publish st live sn x' hseen.1
            (fun i y hy => by rw [hx'r]; exact ho i y hy) (by omega) (by omega)) ?_
          rintro ⟨saved,next,sn2⟩ result
          cases saved
          case Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact result
          dsimp only at result ⊢
          obtain ⟨ready,same,hsn2v,hsn2x,hsn2s⟩ := result
          rw [← same] at hok hstk hstl hstl'
          simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine spec_bind (model.work.schedule next es.length { place := r, cursor := 0#usize }
            ready hok (by omega)) ?_
          rintro ⟨queued,st2⟩ post
          cases queued
          case Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact model.stop post
          obtain ⟨available,hok2,htop2,hst2⟩ := post
          simp only [uncurry, bind_ok, hk1, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨by omega, available, ⟨N ++ [j'.val], ⟨?_, hok2, ?_, ?_, ?_,
            hdbl.push hseen.1 hsn2v hsn2s (by omega)⟩, ?_, ?_⟩, by omega⟩
          · have := seen_push hseen hx' hsn2v hsn2x hjX
            simpa only [List.append_assoc] using this
          · rw [hst2, ← List.append_assoc]
            exact List.rel_append hstk (List.Forall₂.cons hat List.Forall₂.nil)
          · simpa only [List.append_assoc] using hX
          · intro a ha
            rw [← List.append_assoc, ← List.append_assoc] at ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hbd a (by simpa only [List.append_assoc] using ha)
            · simp only [List.mem_singleton] at ha; subst ha; exact hj'l
          · intro ρ' hρ'
            rw [hk1', htake, List.mem_append, List.mem_singleton] at hρ'
            rcases hρ' with hρ' | rfl
            · obtain ⟨i, hi, hie⟩ := hcov ρ' hρ'
              refine ⟨i, ?_, hie⟩
              simp only [List.mem_append] at hi ⊢
              tauto
            · exact ⟨j'.val, by simp, e', he', he'ρ⟩
          · intro i hi e2 he2
            rcases List.mem_append.mp hi with hi | hi
            · exact hreachN i hi e2 he2
            · simp only [List.mem_singleton] at hi
              subst hi
              rw [he'] at he2
              cases he2
              rw [he'ρ]
              exact Reached.read hreach
                (List.mem_map.mpr ⟨e, List.mem_of_getElem? hj, rfl⟩) hρmem
    · have hge : k.val = rs.val.length := by
        have : ¬ k.val < (Slice.len (alloc.vec.Vec.deref rs)).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨live,N, hWk, ?_, hreachN⟩
      rw [hge, hrl, List.take_length] at hcov
      exact hcov
  · exact ⟨by simp,active, [], by simpa using hWk0, by simp, by simp⟩

theorem seenRep_congr {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X Y : List Nat}
    (h : SeenRep v seen X) (hXY : ∀ j, j ∈ X ↔ j ∈ Y) : SeenRep v seen Y := by
  obtain ⟨hx, T, hT, hTn, hTX⟩ := h
  exact ⟨hx, T, hT, hTn, fun j => (hTX j).trans (hXY j)⟩

/-- The state of the walk between two visits: the indices `D` visited, in the order of the visits,
with their indices and the places their rules read, and the indices `S` on the
stack; every read of a visited entry is seen, and every index seen is reached from the root. The
heap has the cells of the first, of the paths found and of the entries visited. -/
def WalkInv (named : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (memo : eval.outcome.Memo)
    (es : List Entry) (h0 : eval.heap.Heap) (π : Place)
    (q : eval.heap.Heap × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec Usize ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × eval.stacks.PlaceStack) : Prop :=
  ∃ D S, Walk memo.entries.val es.length q.2.2.1 q.2.2.2.2.2 D S ∧
    HeapExtends h0 q.1 ∧ WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    q.1.cells.val.length ≤
      h0.cells.val.length + named.size q.2.1.named + (D.map (costAt c es)).sum ∧
    q.2.2.2.1.val.map (·.val) = D ∧
    List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) j => ∃ e, es[j]? = some e ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) rs.val e.reads)
      q.2.2.2.2.1.val D ∧
    (∀ k ∈ D, ∀ e, es[k]? = some e → ∀ r ∈ e.reads,
      ∃ j ∈ D ++ S, ∃ e', es[j]? = some e' ∧ e'.place = r) ∧
    (∀ k ∈ D ++ S, ∀ e, es[k]? = some e → Reached es π e.place) ∧
    (∃ k ∈ D ++ S, ∃ e, es[k]? = some e ∧ e.place = π) ∧
    q.2.1.key.val = c.prog.maxKey ∧ named.Inv ctx c q.1 (Memo.ofEntries es) q.2.1.named

/-- What the walk leaves: a stop for the work, or the entries reached from the root, each with its
reads, as an explanation (`ExplainLaw`), in the order of the answer `es`. -/
def WalkOut (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry) (h0 : eval.heap.Heap) (π : Place)
    (W : Nat)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Explained) eval.storage.Stop ×
      eval.heap.Heap) : Prop :=
  HeapExtends h0 r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
    match r.1 with
    | .Err s => Stopped W s
    | .Ok xs => CellsSmall r.2 ∧
        ∃ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val r.2) xs.val es' ∧
        ExplainLaw c π es' ∧ es'.Sublist es

/-- The entries at the indices of a list and one more. -/
theorem entriesAt_snoc {es : List Entry} {is : List Nat} {k : Nat} {e : Entry} (hk : es[k]? = some e) :
    entriesAt es (is ++ [k]) = entriesAt es is ++ [e] := by
  simp [entriesAt, List.filterMap_append, hk]

/-- The key of a position is the index stored there. -/
theorem keyOf_of {keys : List Usize} {a : Usize} {u : Usize} (h : keys[a.val]? = some u) :
    keyOf keys a = u.val := by
  simp [keyOf, h]

/-- The traversal discovers one permutation of the reachable memo indices.
Any sorting permutation of those indices yields precisely the explanation, in the order of the
answer. The read lists are still in discovery order at this point. -/
structure TraceValid (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry) (π : Place)
    (heap : eval.heap.Heap) (t : eval.machine.Trace) : Prop where
  bound : t.indices.val.length ≤ es.length
  reads : List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) j => ∃ e, es[j]? = some e ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) rs.val e.reads)
    t.reads.val (t.indices.val.map (·.val))
  law : ∀ order : List Usize,
    (order.map (·.val)).Perm (List.range t.indices.val.length) →
    order.Pairwise (KeyLe t.indices.val) →
    ExplainLaw c π (entriesAt es (order.map (keyOf t.indices.val))) ∧
      (entriesAt es (order.map (keyOf t.indices.val))).Sublist es

end Lemma.Machine
