module
public import Proofs.Machine.ExplainStep
public import Proofs.Machine.Eval

/-! The walk of `explain_place` over the finished memo. It visits each entry
reached from the root once: `seen` holds the entries visited or on the stack, the stack holds the
indices still to visit, and each visit checks the room of the rule (`place_room`), steps the rule of
the entry (`explain_step`) and pushes the reads not seen yet (`walk_reads_spec`, `walk_spec`). It
stops only for the work of the answer. -/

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

theorem nodup_length_le {X : List Nat} {n : Nat} (hnd : X.Nodup) (hl : ∀ j ∈ X, j < n) :
    X.length ≤ n := by
  have := (hnd.subperm (fun k hk => List.mem_range.mpr (hl k hk))).length_le
  simpa using this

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
  obtain ⟨j, hj, hvj⟩ := forall₂_getElem?_left hT hx
  exact ⟨j, (hTX j).mp (List.mem_of_getElem? hj), x, hvj, hxr⟩

theorem seen_none {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X : List Nat}
    (h : SeenRep v seen X) {r : eval.outcome.Place} (hf : MemoSpec.IndexFinds seen r none)
    {j : Nat} (hj : RustAt v r j) : j ∉ X := by
  intro hjX
  obtain ⟨-, T, hT, -, hTX⟩ := h
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp ((hTX j).mpr hjX)
  obtain ⟨y, hy, hvy⟩ := forall₂_getElem?_right hT ht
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
  obtain ⟨e, he, hxe⟩ := forall₂_getElem?_left (walk_memo F hext).1 hx
  exact ⟨e, he, hxp ▸ hxe.1, x, hx, hxp, hxe.2⟩

/-- The visit of the reads of the entry `e`: every read gets an index seen, and those not seen
before go on the stack. -/
theorem walk_reads_spec {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap1 : eval.heap.Heap} {π : Place} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (hsmall : es.length ≤ Usize.max / 64)
    (hext : HeapExtends h0 heap1) (hw1 : WfHeap ctx.program.exprs.nodes.val heap1)
    {j : Nat} {e : Entry} (hj : es[j]? = some e) (hreach : Reached es π e.place)
    (rs : alloc.vec.Vec eval.outcome.Place)
    (hrs : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val e.reads)
    (D S0 : List Nat) (seen : eval.outcome.Memo) (stack : eval.stacks.PlaceStack)
    (hWk0 : Walk memo.entries.val es.length seen stack D S0) :
    eval.machine.explain_place_loop0_loop1 memo.entries memo.slots seen stack rs 0#usize ⦃ r =>
      ∃ N, Walk memo.entries.val es.length r.1 r.2 D (S0 ++ N) ∧
        (∀ ρ ∈ e.reads, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
        ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place ⦄ := by
  have hmax := usizeMax_of F.env.2.2.1
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hm := walk_memo F hext
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm.1
  have hrl : rs.val.length = e.reads.length := List.Forall₂.length_eq hrs
  unfold eval.machine.explain_place_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun q : eval.outcome.Memo × eval.stacks.PlaceStack × Usize =>
      rs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rs.val.length ∧ ∃ N,
      Walk memo.entries.val es.length q.1 q.2.1 D (S0 ++ N) ∧
      (∀ ρ ∈ e.reads.take q.2.2.val, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
      ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place)
  · rintro ⟨sn, st, k⟩ ⟨hk, N, hWk, hcov, hreachN⟩
    dsimp only at hk hWk hcov hreachN ⊢
    unfold eval.machine.explain_place_loop0_loop1.body
    have hlen : (alloc.vec.Vec.len rs).val = rs.val.length := by simp
    by_cases hlt : k < alloc.vec.Vec.len rs
    · have hlt' : k.val < rs.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨r, hrk⟩ : ∃ r, rs.val[k.val]? = some r := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨ρ, hρk, hr⟩ := forall₂_getElem?_left hrs hrk
      have hρmem : ρ ∈ e.reads := List.mem_of_getElem? hρk
      have htake : e.reads.take (k.val + 1) = e.reads.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρk]; rfl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by have := rs.property; simp; omega)
      rw [vec_index_ok hrk, bind_ok]
      step with MemoSpec.index_of_spec sn r hWk.1.1 as ⟨o, ho⟩
      cases o with
      | some t =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
        refine (spec_ok (cont (sn, st, k1))).mpr ?_
        dsimp only
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        refine ⟨by omega, ⟨N, hWk, ?_, hreachN⟩, by omega⟩
        intro ρ' hρ'
        rw [hk1', htake, List.mem_append, List.mem_singleton] at hρ'
        rcases hρ' with hρ' | rfl
        · exact hcov ρ' hρ'
        · obtain ⟨i, hi, hiat⟩ := seen_found hWk.1 ho
          obtain ⟨e', he', hpe', -⟩ := walk_entry F hext hiat
          exact ⟨i, hi, e', he', placeFun hpe' (placeMono (HeapSpec.heapExtends_refl _) hr)⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        step with MemoSpec.index_of_spec { entries := memo.entries, slots := memo.slots } r
          F.env.2.2.2.2.2.1.2.2 as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          exfalso
          obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hj ρ hρmem
          obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he0)
          obtain ⟨x0, hx0, hx0e⟩ := forall₂_getElem?_right hm.1 hi0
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
            refine nodup_length_le hX ?_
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
          step with Lemma.Bytes.push_slots_spec sn x' hseen.1
            (fun i y hy => by rw [hx'r]; exact ho i y hy) (by omega) as ⟨sn2, hsn2v, hsn2x, hsn2s⟩
          step with stack_push st es.length { place := r, cursor := 0#usize } hok (by omega)
            (by omega) as ⟨st2, hok2, htop2, hst2⟩
          simp only [bind_ok, hk1, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨by omega, ⟨N ++ [j'.val], ⟨?_, hok2, ?_, ?_, ?_,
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
        have : ¬ k.val < (alloc.vec.Vec.len rs).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨N, hWk, ?_, hreachN⟩
      rw [hge, hrl, List.take_length] at hcov
      exact hcov
  · exact ⟨by simp, [], by simpa using hWk0, by simp, by simp⟩

theorem seenRep_congr {v : List eval.outcome.Entry} {seen : eval.outcome.Memo} {X Y : List Nat}
    (h : SeenRep v seen X) (hXY : ∀ j, j ∈ X ↔ j ∈ Y) : SeenRep v seen Y := by
  obtain ⟨hx, T, hT, hTn, hTX⟩ := h
  exact ⟨hx, T, hT, hTn, fun j => (hTX j).trans (hXY j)⟩

theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {a : α} {m : List β}, List.Forall₂ R (l ++ [a]) m →
      ∃ m1 b, m = m1 ++ [b] ∧ List.Forall₂ R l m1 ∧ R a b
  | [], a, m, h => by
    cases h with
    | cons hab hnil =>
      cases hnil
      exact ⟨[], _, rfl, List.Forall₂.nil, hab⟩
  | x :: l, a, m, h => by
    cases h with
    | cons hxy hrest =>
      obtain ⟨m1, b, rfl, h1, hab⟩ := forall₂_snoc_inv hrest
      exact ⟨_ :: m1, b, rfl, List.Forall₂.cons hxy h1, hab⟩

/-- The state of the walk between two visits: the indices `D` visited, in the order of the visits,
with their places, their indices and the places their rules read, and the indices `S` on the
stack; every read of a visited entry is seen, and every index seen is reached from the root. The
heap has the cells of the first, of the paths found and of the entries visited. -/
def WalkInv (named : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (memo : eval.outcome.Memo)
    (es : List Entry) (h0 : eval.heap.Heap) (π : Place)
    (q : eval.heap.Heap × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × eval.stacks.PlaceStack) : Prop :=
  ∃ D S, Walk memo.entries.val es.length q.2.2.1 q.2.2.2.2.2.2 D S ∧
    HeapExtends h0 q.1 ∧ WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    q.1.cells.val.length ≤
      h0.cells.val.length + named.size q.2.1.named + (D.map (costAt c es)).sum ∧
    q.2.2.2.2.1.val.map (·.val) = D ∧
    List.Forall₂ (fun p j => RustAt memo.entries.val p j) q.2.2.2.1.val D ∧
    List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) j => ∃ e, es[j]? = some e ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) rs.val e.reads)
      q.2.2.2.2.2.1.val D ∧
    (∀ k ∈ D, ∀ e, es[k]? = some e → ∀ r ∈ e.reads,
      ∃ j ∈ D ++ S, ∃ e', es[j]? = some e' ∧ e'.place = r) ∧
    (∀ k ∈ D ++ S, ∀ e, es[k]? = some e → Reached es π e.place) ∧
    (∃ k ∈ D ++ S, ∃ e, es[k]? = some e ∧ e.place = π) ∧
    q.2.1.key.val = c.prog.maxKey ∧ named.Inv ctx c q.1 (Memo.ofEntries es) q.2.1.named

/-- What the walk leaves: a stop for the work, or the entries reached from the root, each with its
reads, as an explanation (`ExplainLaw`). -/
def WalkOut (ctx : eval.context.Ctx) (c : Ctx) (h0 : eval.heap.Heap) (π : Place) (W : Nat)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Explained) eval.storage.Stop ×
      eval.heap.Heap) : Prop :=
  HeapExtends h0 r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
    match r.1 with
    | .Err s => Stopped W s
    | .Ok xs => CellsSmall r.2 ∧
        ∃ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val r.2) xs.val es' ∧
        ExplainLaw c π es'

/-- The entries at the indices of a list and one more. -/
theorem entriesAt_snoc {es : List Entry} {is : List Nat} {k : Nat} {e : Entry} (hk : es[k]? = some e) :
    entriesAt es (is ++ [k]) = entriesAt es is ++ [e] := by
  simp [entriesAt, List.filterMap_append, hk]

/-- The key of a position is the index stored there. -/
theorem keyOf_of {keys : List Usize} {a : Usize} {u : Usize} (h : keys[a.val]? = some u) :
    keyOf keys a = u.val := by
  simp [keyOf, h]

/-- The output of the explanation: each entry visited, in the order `order`, with its place, its
outcome and the places its rule reads. -/
theorem explain_out_spec {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heapF : eval.heap.Heap} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W)
    (hext : HeapExtends h0 heapF) {D : List Nat} (places : alloc.vec.Vec eval.outcome.Place)
    (indices : alloc.vec.Vec Usize) (reads_of : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (hind : indices.val.map (·.val) = D)
    (hpl : List.Forall₂ (fun p j => RustAt memo.entries.val p j) places.val D)
    (hro : List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) j => ∃ e, es[j]? = some e ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heapF) rs.val e.reads) reads_of.val D)
    (order : alloc.vec.Vec Usize) (hord : ∀ a ∈ order.val, a.val < D.length) :
    eval.machine.explain_place_loop0_loop0 memo.entries places indices reads_of order
      (alloc.vec.Vec.new eval.outcome.Explained) 0#usize ⦃ xs =>
      List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heapF) xs.val
        (entriesAt es (order.val.map (keyOf indices.val))) ⦄ := by
  unfold eval.machine.explain_place_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Explained × Usize =>
      order.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ order.val.length ∧
      List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heapF) q.1.val
        (entriesAt es ((order.val.take q.2.val).map (keyOf indices.val))))
  · rintro ⟨xs, k⟩ ⟨hk, hxs⟩
    dsimp only at hk hxs ⊢
    unfold eval.machine.explain_place_loop0_loop0.body
    have hlen : (alloc.vec.Vec.len order).val = order.val.length := by simp
    by_cases hlt : k < alloc.vec.Vec.len order
    · have hlt' : k.val < order.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨a, hak⟩ : ∃ a, order.val[k.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have haD : a.val < D.length := hord a (List.mem_of_getElem? hak)
      obtain ⟨p, hpa, hpat⟩ : ∃ p, places.val[a.val]? = some p ∧ ∃ d, D[a.val]? = some d ∧
          RustAt memo.entries.val p d := by
        have hl : places.val.length = D.length := List.Forall₂.length_eq hpl
        obtain ⟨d, hd, hpd⟩ := forall₂_getElem?_left hpl
          (List.getElem?_eq_getElem (l := places.val) (i := a.val) (by omega))
        exact ⟨_, List.getElem?_eq_getElem (by omega), d, hd, hpd⟩
      obtain ⟨d, hd, hat⟩ := hpat
      obtain ⟨i1, hi1⟩ : ∃ i1, indices.val[a.val]? = some i1 := by
        have hl : indices.val.length = D.length := by rw [← hind, List.length_map]
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hi1d : i1.val = d := by
        rw [← hind, List.getElem?_map, hi1] at hd
        simpa using hd
      obtain ⟨rsv, hrsv⟩ : ∃ rsv, reads_of.val[a.val]? = some rsv := by
        have hl : reads_of.val.length = D.length := List.Forall₂.length_eq hro
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨d', hd', e', he', hrs⟩ := forall₂_getElem?_left hro hrsv
      rw [hd] at hd'
      cases hd'
      obtain ⟨e, he, hpe, x, hx, hxp, hxo⟩ := walk_entry F hext hat
      rw [he] at he'
      cases he'
      rw [vec_index_ok hak, bind_ok, vec_index_ok hpa, bind_ok, vec_index_ok hi1, bind_ok,
        vec_index_ok (by rw [hi1d]; exact hx), bind_ok, vec_index_ok hrsv, bind_ok]
      step with copy_places_spec (alloc.vec.Vec.deref rsv) as ⟨cp, hcp⟩
      have hxsl : xs.val.length < Usize.max := by
        have := List.Forall₂.length_eq hxs
        have h1 : (entriesAt es ((order.val.take k.val).map (keyOf indices.val))).length ≤
            k.val := by
          unfold entriesAt
          refine (List.length_filterMap_le _ _).trans ?_
          simp
        have := order.property
        omega
      step with alloc.vec.Vec.push_spec xs
        ({ place := p, outcome := x.outcome, reads := cp } : eval.outcome.Explained) hxsl as
        ⟨xs1, hxs1⟩
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := order.property; simp; omega)
      rw [hk1, bind_ok, spec_ok]
      dsimp only
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      refine ⟨by omega, ?_, by omega⟩
      rw [hxs1, hk1', List.take_add_one, hak]
      simp only [Option.toList_some, List.map_append, List.map_singleton]
      rw [keyOf_of hi1, hi1d, entriesAt_snoc he]
      refine List.rel_append hxs (List.Forall₂.cons ⟨hpe, hxo, ?_⟩ List.Forall₂.nil)
      have hcpv : cp.val = rsv.val := by rw [hcp]; simp [alloc.vec.Vec.deref]
      rw [hcpv]
      exact hrs
    · have hge : k.val = order.val.length := by
        have : ¬ k.val < (alloc.vec.Vec.len order).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hge, List.take_length] at hxs
      exact hxs
  · exact ⟨by simp, by simp [entriesAt]⟩

/-- The walk visits the entries reached from the root, each once, and gives them in the order of
the answer; it stops only for the work. -/
theorem walk_spec {named : NamedModel} {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W)
    (q : eval.heap.Heap × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × eval.stacks.PlaceStack)
    (hq : WalkInv named ctx c memo es h0 π q) :
    eval.machine.explain_place_loop0 ctx.program ctx.annotations ctx.tables ctx.request q.1
      memo.entries memo.slots q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2
      ⦃ r => WalkOut ctx c h0 π W r ⦄ := by
  have hmax := usizeMax_of F.env.2.2.1
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hroom := F.room
  unfold eval.machine.explain_place_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × eval.stacks.PlaceStack =>
      es.length - q.2.2.2.2.1.val.length)
    (inv := WalkInv named ctx c memo es h0 π)
  · rintro ⟨heap, trail, sn, places, indices, reads_of, st⟩
      ⟨D, S, hW, hext, hw, hcs, hlen, hind, hpl, hro, hcl, hre, hrt, hkey, hninv⟩
    dsimp only at hW hext hw hcs hlen hind hpl hro hcl hre hrt hkey hninv ⊢
    have hDl : indices.val.length = D.length := by rw [← hind, List.length_map]
    have hDS : (D ++ S).length ≤ es.length := nodup_length_le hW.2.2.2.1 hW.2.2.2.2.1
    have hSl : S.length = st.top.val := by
      rw [← List.Forall₂.length_eq hW.2.2.1, stackOf_length hW.2.1]
    unfold eval.machine.explain_place_loop0.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    have hmemo : eval.outcome.Memo.mk memo.entries memo.slots = memo := rfl
    simp only [hctx, hmemo]
    step with stack_is_empty st as ⟨b, hb⟩
    by_cases hbt : b = true
    · subst hbt
      have hb' : st.top.val = 0 := by simpa using hb.symm
      have hS : S = [] := List.length_eq_zero_iff.mp (by omega)
      subst hS
      simp only [ite_true]
      simp only [List.append_nil] at hW hcl hre hrt
      have hDnd : D.Nodup := by simpa using hW.2.2.2.1
      have hDlt : ∀ j ∈ D, j < es.length := by simpa using hW.2.2.2.2.1
      step with order_by_keys_spec (alloc.vec.Vec.deref indices) as ⟨order, hperm, hsorted⟩
      have hdv : (alloc.vec.Vec.deref indices).val = indices.val := by simp [alloc.vec.Vec.deref]
      rw [hdv] at hperm hsorted
      have hord : ∀ a ∈ order.val, a.val < D.length := by
        intro a ha
        have := hperm.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
        rw [List.mem_range] at this
        omega
      step with explain_out_spec F hext places indices reads_of hind hpl hro order hord as
        ⟨xs, hxs⟩
      refine ⟨hext, hw, hcs, _, hxs, ?_⟩
      -- the indices of the explanation are those visited, in increasing order
      have hD : (List.range indices.val.length).map
          (fun t : Nat => (indices.val[t]?.getD 0#usize).val) = D := by
        rw [← hind]
        apply List.ext_getElem (by simp)
        intro t h1 h2
        simp at h1
        simp [List.getElem?_eq_getElem h1]
      have hisP : (order.val.map (keyOf indices.val)).Perm D := by
        have : order.val.map (keyOf indices.val) = (order.val.map (·.val)).map
            (fun t : Nat => (indices.val[t]?.getD 0#usize).val) := by
          rw [List.map_map]; rfl
        rw [this, ← hD]
        exact hperm.map _
      have hmem : ∀ k, k ∈ order.val.map (keyOf indices.val) ↔ k ∈ D := fun k => hisP.mem_iff
      have hsortle : (order.val.map (keyOf indices.val)).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr hsorted
      have hsortlt : (order.val.map (keyOf indices.val)).Pairwise (· < ·) :=
        (hsortle.and (hisP.nodup_iff.mpr hDnd)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
      refine explainLaw_of_indices hA (fun k hk => hDlt k ((hmem k).mp hk)) hsortlt ?_ ?_ ?_
      · obtain ⟨k, hk, hke⟩ := hrt
        exact ⟨k, (hmem k).mpr hk, hke⟩
      · intro k hk e he r hr
        obtain ⟨j, hj, hje⟩ := hcl k ((hmem k).mp hk) e he r hr
        exact ⟨j, (hmem j).mpr hj, hje⟩
      · intro k hk e he
        exact hre k ((hmem k).mp hk) e he
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      have hne : st.top.val ≠ 0 := by
        intro h0
        have : (false = decide (st.top.val = 0)) := hb
        simp [h0] at this
      obtain ⟨hseen, hok, hstk, hnd, hbd, hdbl⟩ := hW
      step with stack_pop st es.length hok hne as ⟨p, st1, hr1, hr2, hr3⟩
      rw [hr3] at hstk
      obtain ⟨S1, j, rfl, hstk1, hpj⟩ := forall₂_snoc_inv hstk
      have hDlt : D.length < es.length := by
        simp only [List.length_append, List.length_singleton] at hDS; omega
      step with MemoSpec.index_of_spec memo p.place F.env.2.2.2.2.2.1.2.2 as ⟨o, ho⟩
      cases o with
      | none =>
        exfalso
        obtain ⟨x, hx, hxp⟩ := hpj
        exact ho j x hx hxp
      | some i =>
        dsimp only
        obtain ⟨x, hx, hxp⟩ := ho
        have hm := walk_memo F hext
        have hij : i.val = j := by
          obtain ⟨y, hy, hyp⟩ := hpj
          exact memo_index_unique hn hw hm hA.1 hx hy (hxp.trans hyp.symm)
        obtain ⟨e, hj, hpe, -⟩ := walk_entry F hext hpj
        have hsum : (D.map (costAt c es)).sum ≤ (es.map (explCost c)).sum :=
          cost_sub_le es (explCost c) (List.nodup_append.mp hnd).1
            (fun k hk => hbd k (List.mem_append_left _ hk))
        have henv : AnswerEnv ctx heap c memo es :=
          stepEnv_extend F.env hext hw hm hA hcs F.env.doubled
        have hsz := named.size_le hninv
        have hcellsW : heap.cells.val.length ≤ W := by omega
        refine spec_bind (place_room_spec henv hpe trail.key hkey) ?_
        intro r1 hpr
        cases r1 with
        | Err s =>
          have hst : Stopped W s :=
            ⟨hpr.1, placeRoomStop_work F.work hA (fun _ _ h => h) hcellsW le_rfl hj rfl hpr.2⟩
          have hout : WalkOut ctx c h0 π W (.Err s, heap) := ⟨hext, hw, hst⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hpr' : PlaceRoomOk c es e.place heap := hpr
        have hsmall : es.length ≤ Usize.max / 64 := hpr'.2.1
        obtain ⟨r, np, heap1, hrun, hext1, hw1, hcs1, hx1, hinv1, hpost⟩ :=
          explain_step named F.allE F.db F.num F.has henv hj hpr' hninv hpe
        rw [hrun]
        simp only [bind_ok]
        have hext01 : HeapExtends h0 heap1 := HeapSpec.heapExtends_trans hext hext1
        match r, hpost with
        | .Err s, hpost =>
          have hst : Stopped W s := by
            refine ⟨hpost.1, ?_⟩
            rcases hpost.2 with hreads | ⟨hfull, hfound⟩
            · have := F.work.reads e (List.mem_of_getElem? hj)
              omega
            · have := named.size_le hinv1
              omega
          have hout : WalkOut ctx c h0 π W (.Err s, heap1) := ⟨hext01, hw1, hst⟩
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | .Ok (.Need q' k'), hpost => exact hpost.elim
        | .Ok (.Done rs o), ⟨hrs, hlen1⟩ =>
        have hjD : ∀ k, k ∈ D ++ (S1 ++ [j]) ↔ k ∈ D ++ [j] ++ S1 := by
          intro k; simp only [List.mem_append, List.mem_singleton]; tauto
        have hnd' : (D ++ [j] ++ S1).Nodup := by
          refine (List.Perm.nodup_iff ?_).mp hnd
          rw [List.append_assoc]
          exact List.Perm.append_left D List.perm_append_comm
        have hW1 : Walk memo.entries.val es.length sn st1 (D ++ [j]) S1 :=
          ⟨seenRep_congr hseen hjD, ⟨by rw [hr1]; have := hok.1; omega, by rw [hr1]; exact hok.2⟩,
            hstk1, hnd', fun k hk => hbd k ((hjD k).mpr hk), hdbl⟩
        have hreach : Reached es π e.place := hre j (by simp) e hj
        step with walk_reads_spec F hsmall hext01 hw1 hj hreach rs hrs (D ++ [j]) S1 sn st1 hW1 as
          ⟨sn2, st2, N, hW2, hcov2, hreN⟩
        step with alloc.vec.Vec.push_spec places p.place
          (by rw [List.Forall₂.length_eq hpl]; omega) as ⟨places1, hpl1⟩
        step with alloc.vec.Vec.push_spec indices i (by omega) as ⟨indices1, hind1⟩
        step with alloc.vec.Vec.push_spec reads_of rs
          (by rw [List.Forall₂.length_eq hro]; omega) as ⟨reads_of1, hro1⟩
        refine ⟨⟨D ++ [j], S1 ++ N, hW2, hext01, hw1, hcs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkey,
          hinv1⟩, ?_⟩
        · have hc : costAt c es j = explCost c e := by simp [costAt, hj]
          dsimp only
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hc]
          omega
        · rw [hind1, List.map_append, hind, List.map_singleton, hij]
        · rw [hpl1]
          exact List.rel_append hpl (List.Forall₂.cons hpj List.Forall₂.nil)
        · rw [hro1]
          refine List.rel_append (hro.imp fun rs' k ⟨e', he', hrs'⟩ =>
            ⟨e', he', placesMono hext1 hrs'⟩) (List.Forall₂.cons ⟨e, hj, hrs⟩ List.Forall₂.nil)
        · intro k hk e' he' r hr
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨j0, hj0, hj0e⟩ := hcl k hk e' he' r hr
            refine ⟨j0, ?_, hj0e⟩
            simp only [List.mem_append, List.mem_singleton] at hj0 ⊢
            tauto
          · simp only [List.mem_singleton] at hk
            subst hk
            rw [hj] at he'
            cases he'
            exact hcov2 r hr
        · intro k hk e' he'
          have : k ∈ D ++ (S1 ++ [j]) ∨ k ∈ N := by
            simp only [List.mem_append, List.mem_singleton] at hk ⊢
            tauto
          rcases this with hk | hk
          · exact hre k hk e' he'
          · exact hreN k hk e' he'
        · obtain ⟨k, hk, hke⟩ := hrt
          refine ⟨k, ?_, hke⟩
          simp only [List.mem_append, List.mem_singleton] at hk ⊢
          tauto
        · rw [hind1, List.length_append, List.length_singleton]
          omega
  · exact hq

/-- `explain_place` on the memo of an answer for every place of the request and a place with an
entry gives the entries reached from the place, each with its reads, as an explanation
(`ExplainLaw`), or it stops for the work. -/
theorem explain_place_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (root : eval.outcome.Place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val h0 root π) (hπ : HasEntry es π) :
    eval.machine.explain_place ctx h0 memo root ⦃ r => WalkOut ctx c h0 π W r ⦄ := by
  have hmax := usizeMax_of F.env.2.2.1
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hw0 : WfHeap ctx.program.exprs.nodes.val h0 := F.env.2.1.2.2.1
  have hm0 : MemoRep c ctx.program.exprs.nodes.val h0 memo es := F.env.2.2.2.2.2.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm0.1
  have hsmall : 2 * es.length ≤ Usize.max := by
    have h1 : 2 * memo.entries.val.length ≤ memo.slots.val.length := F.env.doubled.1
    have h2 := memo.slots.property
    rw [hvl] at h1
    scalar_tac
  unfold eval.machine.explain_place
  rw [run_room_ok F.env.1 F.env.2.2.1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with trail_new_spec named F.env.1 (Memo.ofEntries es) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  step with Lemma.Bytes.memo_new_slots_spec as ⟨seen0, hs0, hs0x, hs0s⟩
  step with stack_new as ⟨st0, hst0, htop0, hitems0⟩
  step with MemoSpec.index_of_spec memo root hm0.2.2 as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨e, he, hep⟩ := hπ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨x, hx, hxe⟩ := forall₂_getElem?_right hm0.1 hi
    have hpx : PlaceRep ctx.program.exprs.nodes.val h0 x.place π := hep ▸ hxe.1
    exact ho i x hx ((placeRep_eq_iff hw0 hn hpx hroot).mpr rfl)
  | some i0 =>
    dsimp only
    obtain ⟨x, hx, hxr⟩ := ho
    have hat : RustAt memo.entries.val root i0.val := ⟨x, hx, hxr⟩
    obtain ⟨e0, he0, hpe0, -⟩ := walk_entry F (HeapSpec.heapExtends_refl _) hat
    have he0π : e0.place = π := placeFun hpe0 hroot
    have hi0 : i0.val < es.length := by rw [← hvl]; exact (List.getElem?_eq_some_iff.mp hx).1
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx, bind_ok]
    step with Lemma.Bytes.push_slots_spec seen0 x hs0x (fun i y hy => by simp [hs0] at hy)
      (by rw [hs0]; simp; omega) as ⟨seen1, hs1, hs1x, hs1s⟩
    have hdb0 : Lemma.Bytes.MemoDoubled seen0 := by
      unfold Lemma.Bytes.MemoDoubled
      rw [hs0, hs0s]
      exact Lemma.Bytes.doubled_new
    have hdb1 : Lemma.Bytes.MemoDoubled seen1 :=
      hdb0.push hs0x hs1 hs1s (by rw [hs0]; simp; omega)
    have hok0 : StackOk st0 es.length := ⟨by simp [htop0], by simp [hitems0]⟩
    step with stack_push st0 es.length { place := root, cursor := 0#usize } hok0 (by omega)
      (by omega) as ⟨st1, hok1, htop1, hstk1⟩
    refine walk_spec F (h0, trail, seen1, alloc.vec.Vec.new eval.outcome.Place,
      alloc.vec.Vec.new Usize, alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place), st1) ?_
    refine ⟨[], [i0.val], ⟨⟨hs1x, [i0.val], ?_, List.nodup_singleton _, fun j => Iff.rfl⟩, hok1,
      ?_, List.nodup_singleton _, ?_, hdb1⟩, HeapSpec.heapExtends_refl _, hw0,
      F.env.2.2.2.2.2.2.2.1,
      by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new], by simp, ?_, ?_, hkey, hninv⟩
    · rw [hs1, hs0]
      exact List.Forall₂.cons hx List.Forall₂.nil
    · rw [hstk1, hst0]
      exact List.Forall₂.cons hat List.Forall₂.nil
    · intro j hj
      simp only [List.nil_append, List.mem_singleton] at hj
      subst hj
      exact hi0
    · intro k hk e he
      simp only [List.nil_append, List.mem_singleton] at hk
      subst hk
      rw [he0] at he
      cases he
      rw [he0π]
      exact Reached.here
    · exact ⟨i0.val, by simp, e0, he0, he0π⟩

end Lemma.Machine
