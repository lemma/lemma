module
public import Proofs.Query.RustCloseBaseL

/-! Route B, layer 6 (rd-run-20): **`Machine::node_of` in the ledger** (`node_of_specL`). The keys it
interns (`path_of` of the innermost root of the path of the entry, `zero_to_one` of it) are
objects of the universe (`hU`); the step is a step of the world of the run that changes only the
heap. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {wid : Bool} {G : List Key → Prop}

/-- **`Machine::node_of`** in the ledger: the node of the region entered at the place of the id
`c` of the table, the node the index `nodes` has for it, or a new node whose root is the innermost
root of the path of the place and whose entry is the place. -/
theorem node_of_specL {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) (hE : EntryBase a)
    {W : eval.query.world.World} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (hsite : SiteSpec nodes W.ctx w) {c : Usize} {π : Place} (hc : ps[c.val]? = some π)
    (hroot : ∃ n, RootAt π.frame.instance.path n)
    (hex : ∀ n, RootAt π.frame.instance.path n →
      ∃ dd, w.ctx.evidence.site (Demand.zeroToOne (π.frame.instance.path.take n)) = some dd)
    (hU : ∀ n, RootAt π.frame.instance.path n → (∀ m, RootAt π.frame.instance.path m → m ≤ n) →
      KeysCover Λ.U T (π.frame.instance.path.take n) ∧
        KeysCover Λ.U T (Demand.zeroToOne (π.frame.instance.path.take n)))
    (hroomN : a.nodes + 1 < Usize.max) (hroomI : M.nodes.entries.val.length + 2 ≤ Usize.max) :
    eval.query.machine.Machine.node_of M W heap c ⦃ r =>
      r.2.2.1 = W ∧ MStepL nodes Λ ctx w wid G W heap ps T W r.2.2.2 ps T ∧
      RegionWork M W heap c r.2.1 r.2.2.2 ∧ SameGraph M r.2.1 ∧ r.2.1.classes = M.classes ∧
      r.2.1.nodes.entries.val.length ≤ M.nodes.entries.val.length + 1 ∧
      ∃ a', MachRep vals r.2.2.2 ps r.2.1 a' ∧ EntryBase a' ∧
        (a' = a ∨ a' = cNode a (a'.base r.1.val) (some π)) ∧
        r.1.val < a'.nodes ∧ a'.entry r.1.val = some π ∧
        Innermost π.frame.instance.path (a'.base r.1.val).length ∧
        (a'.base r.1.val).length ≠ 0 ∧
        a'.base r.1.val = π.frame.instance.path.take (a'.base r.1.val).length ⦄ := by
  have hw := hM.wf
  have hT : PlaceTableRep nodes heap W.table ps := hM.rep.table
  have hroom : heap.cells.val.length + 2 * π.frame.instance.path.length < Usize.max := by
    have := table_path_le hw hT hc
    have := hM.small_le
    omega
  unfold eval.query.machine.Machine.node_of
  step with get_spec M.nodes (c, 0#usize, 0#usize) h.nodesWf as ⟨o, ho⟩
  cases o with
  | some n =>
    rw [spec_ok]
    have hk : keyGet M.nodes c.val 0 0 = some n.val := by simpa using ho.symm
    obtain ⟨-, -, x, hx, hxe⟩ := h.nodesGet _ _ _ _ hk
    obtain ⟨-, -, h3⟩ := h.out.ctx _ x hx
    have hn : n.val < a.nodes := by rw [← h.out.nodes]; exact (List.getElem?_eq_some_iff.mp hx).1
    have hen : a.entry n.val = some π := by
      cases hx' : x.entry with
      | none => rw [hx'] at hxe; cases hxe
      | some c' =>
        rw [hx'] at hxe h3
        simp only [Option.map_some, Option.some.injEq] at hxe
        cases he : a.entry n.val with
        | none => rw [he] at h3; exact absurd h3 (by simp [EntryRep])
        | some π' =>
          rw [he] at h3
          simp only [EntryRep] at h3
          rw [hxe, hc] at h3
          cases h3
          rfl
    obtain ⟨hi, hl, hb⟩ := hE _ _ hn hen
    exact ⟨rfl, MStepL.refl hM, ⟨.refl,.inl ⟨rfl,rfl⟩⟩, sameGraph_refl M, rfl,
      Nat.le_add_right _ _, a, h, hE,
      Or.inl rfl, hn, hen, hi, hl, hb⟩
  | none =>
    have hk : keyGet M.nodes c.val 0 0 = none := by simpa using ho.symm
    step with (with_call (placeTable_place_spec hT hc)) as ⟨p, placeCall, hp, _⟩
    step with placeCopy hw hp (closeCells hM) as ⟨segs, copy, hsegs⟩
    have hsl : segs.val.length < Usize.max := by rw [hsegs.length_eq]; omega
    step with (with_call (innermost_root_spec (segs := alloc.vec.Vec.deref segs)
      (by simpa [alloc.vec.Vec.deref] using hsegs) (by simpa [alloc.vec.Vec.deref] using hsl))) as
      ⟨len, rootCall, hl0, hlr, hlmax⟩
    obtain ⟨n0, hn0⟩ := hroot
    have hlne : len.val ≠ 0 := fun h0 => hl0 h0 n0 hn0
    have hrl := hlr hlne
    have hll : len.val ≤ π.frame.instance.path.length := hrl.le_length
    have hne : ¬ (len = 0#usize) := fun h0 => hlne (by simp [h0])
    simp only [hne, not_false_eq_true, massert, ↓reduceIte, bind_ok]
    step with (with_call (alloc.vec.Vec.index_RangeTo_spec segs { «end» := len }
      (by simp; rw [hsegs.length_eq]; exact hll))) as ⟨s1, sliceCall, hs1v, hs1l⟩
    have hs1 : List.Forall₂ SegRep s1.val (π.frame.instance.path.take len.val) := by
      rw [hs1v]
      simpa [List.slice] using List.forall₂_take len.val hsegs
    obtain ⟨hU1, hU2⟩ := hU _ hrl hlmax
    step with (with_call (path_of_specL hM s1 _ hs1 (by rw [hs1.length_eq]; simp; omega) hU1)) as
      ⟨base, heap1, pathCall, hbase, hst1⟩
    have hBl : (π.frame.instance.path.take len.val).length = len.val := by simp; omega
    have hsm1 := hst1.stateL.small_le
    step with (with_call (zero_to_one_specL hst1.stateL base _ hbase (by rw [hBl]; omega) hU2)) as
      ⟨one, heap2, normCall, hone, hst2⟩
    have hext1 := hst1.ext
    have hext2 := hst2.ext
    have hw1 := hst1.stateL.wf
    have hw2 := hst2.stateL.wf
    obtain ⟨dd, hdd⟩ := hex _ hrl
    step with hsite heap2 one (Demand.zeroToOne (π.frame.instance.path.take len.val)) hw2
      hone as ⟨o1, ho1, _⟩
    cases o1 with
    | none => simp [hdd] at ho1
    | some d =>
      have hext12 := heapExtends_trans hext1 hext2
      have hb2 := pathRep_mono hext2 hbase
      step with key_rows_spec heap2 hw2 base _ hb2 as ⟨rows, _⟩
      have hcl : M.out.contexts.val.length < Usize.max := by rw [h.out.nodes]; omega
      obtain ⟨v1, hv1, hvv1⟩ := QuerySearch.vpush_ok M.out.contexts
        (⟨some c, base, len, d, rows⟩ : eval.query.machine.Context) hcl
      rw [hv1, bind_ok]
      step with (with_call idSet_new_spec) as ⟨is, newCall, his⟩
      have hpl : M.out.places.val.length < Usize.max := by rw [h.out.placesLen]; omega
      obtain ⟨v2, hv2, hvv2⟩ := QuerySearch.vpush_ok M.out.places is hpl
      rw [hv2, bind_ok]
      step with (with_call (insert_spec M.nodes (c, 0#usize, 0#usize)
        (alloc.vec.Vec.len M.out.contexts) h.nodesWf (fun _ => hroomI))) as ⟨added, kt, insertCall, hins, hkt⟩
      have hget := keyGet_inserted hins
      have hlenc : (alloc.vec.Vec.len M.out.contexts).val = a.nodes := by
        simp [alloc.vec.Vec.len, h.out.nodes]
      set B := π.frame.instance.path.take len.val with hBdef
      have hctxR : ContextRep heap2 ps
          (⟨some c, base, len, d, rows⟩ : eval.query.machine.Context) B (some π) :=
        ⟨hb2, hBl.symm, hc⟩
      have hout := closedRep_addNode (closedRep_mono hext12 h.out) hctxR his hvv1 hvv2
      have hbB : (cNode a B (some π)).base a.nodes = B := by simp [cNode]
      have hinn : Innermost π.frame.instance.path B.length := by
        rw [hBl]; exact Or.inr ⟨hrl, hlmax⟩
      have hnlen : kt.entries.val.length ≤ M.nodes.entries.val.length + 1 := by
        rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
        · rw [he]; simp
        · rw [he]; omega
      refine ⟨hst1.trans hst2,
        ⟨((Writes.contexts (m := M) hv1).trans (.places newCall hv2)).trans (.node insertCall),
          .inr ⟨p,segs,len,s1,heap1,base,placeCall,copy,rootCall,sliceCall,Machine.GlobalBytes.pathBuilt pathCall (closeCells hst1.stateL),
            rootCopies hw1 hbase hext2 hw2 ⟨_,hone⟩ normCall
            (closeCells hst2.stateL)⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, hnlen,
        cNode a B (some π),
        ⟨hout, hkt, fun c' b dd' n hn => ?_, fun n x c' hx hxe => ?_, h.classesWf,
          fun r b dd' n hn => ?_, fun n x hn0 hx hxe => ?_, h.edgesWf, h.edgesGet, ?_,
          fun q hq => ?_, h.classesNz, h.edgesNd⟩, fun n π' hn he => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hget] at hn
        cases hold : keyGet M.nodes c' b dd' with
        | some n0 =>
          rw [hold] at hn
          simp only [Option.some_or, Option.some.injEq] at hn
          subst hn
          obtain ⟨hb, hd, x, hx, hxe⟩ := h.nodesGet c' b dd' n0 hold
          exact ⟨hb, hd, x, by rw [hvv1]; exact getElem?_append_of hx, hxe⟩
        | none =>
          rw [hold] at hn
          simp only [Option.none_or] at hn
          split at hn
          · rename_i hkey
            obtain ⟨hr, hb, hd⟩ := hkey
            simp only [Option.some.injEq] at hn
            subst hn
            refine ⟨by simpa using hb.symm, by simpa using hd.symm,
              (⟨some c, base, len, d, rows⟩ : eval.query.machine.Context), ?_, by simpa using hr⟩
            rw [hvv1]
            simp [alloc.vec.Vec.len]
          · cases hn
      · rw [hvv1] at hx
        rw [hget]
        by_cases hn : n < M.out.contexts.val.length
        · rw [List.getElem?_append_left hn] at hx
          rw [h.nodesAll n x c' hx hxe]
          rfl
        · rw [List.getElem?_append_right (by omega)] at hx
          have hnl : n = M.out.contexts.val.length := by
            have := (List.getElem?_eq_some_iff.mp hx).1
            simp at this
            omega
          rw [hnl, Nat.sub_self] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          simp only [Option.some.injEq] at hxe
          subst hxe
          simp only [hk, Option.none_or]
          simp [hnl, alloc.vec.Vec.len]
      · obtain ⟨hb, hd, hn0, x, hx, hxe, hxb⟩ := h.classesGet r b dd' n hn
        exact ⟨hb, hd, hn0, x, by rw [hvv1]; exact getElem?_append_of hx, hxe, hxb⟩
      · rw [hvv1] at hx
        by_cases hn : n < M.out.contexts.val.length
        · rw [List.getElem?_append_left hn] at hx
          exact h.classesAll n x hn0 hx hxe
        · rw [List.getElem?_append_right (by omega)] at hx
          have : n - M.out.contexts.val.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1
            simp at this
            omega
          rw [this] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          cases hxe
      · obtain ⟨x, hx, hxe, hxb⟩ := h.ctx0
        exact ⟨x, by rw [hvv1]; exact getElem?_append_of hx, hxe, hxb⟩
      · obtain ⟨s0, ys, h0, hys, hq0⟩ := h.work q hq
        exact ⟨s0, ys, by rw [hvv2]; exact getElem?_append_of h0, hys, hq0⟩
      · by_cases hna : n = a.nodes
        · subst hna
          simp only [cNode, Function.update_self, Option.some.injEq] at he ⊢
          subst he
          exact ⟨hinn, by rw [hBl]; exact hlne, by rw [hBl]⟩
        · have hn' : n < a.nodes := by simp [cNode] at hn; omega
          simp only [cNode, Function.update_of_ne hna] at he ⊢
          exact hE n π' hn' he
      · right; rw [hlenc, hbB]
      · rw [hlenc]; simp [cNode]
      · rw [hlenc]; simp [cNode]
      · rw [hlenc, hbB]; exact hinn
      · rw [hlenc, hbB, hBl]; exact hlne
      · rw [hlenc, hbB, hBl]

end Lemma.Link.QueryClose
