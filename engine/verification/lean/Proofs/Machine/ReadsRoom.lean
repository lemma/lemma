module
public import Proofs.Machine.KnownValue
public import Proofs.Machine.PlaceRoom
public import Proofs.Machine.TreeRoom
public import Proofs.Steps.GivenReadsTop

/-! `paths::reads_room`: whether one step can hold the places read on the paths that a supplied
value names. It stops only when the rule of the `given` reads more places than a 64th of the
indices, or the value costs more. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec

/-- The places read on a known path. -/
noncomputable def readsLen (known : eval.given.KnownPaths) (q : Usize) : Nat :=
  open Classical in
  if h : ∃ kp, eval.given.KnownPaths.of known q = ok kp then (choose h).reads.val.length else 0

theorem readsLen_of {known : eval.given.KnownPaths} {q : Usize} {kp : eval.given.KnownPath}
    (h : eval.given.KnownPaths.of known q = ok kp) : readsLen known q = kp.reads.val.length := by
  have hex : ∃ kp, eval.given.KnownPaths.of known q = ok kp := ⟨kp, h⟩
  unfold readsLen
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hc := (Classical.choose_spec hex).symm.trans h
  simp only [ok.injEq] at hc
  rw [hc]

/-- The places that reading the units of the paths `qs` holds at most: those read on each path
and one more. -/
noncomputable def readsCost (known : eval.given.KnownPaths) (qs : List Usize) : Nat :=
  (qs.map fun q => readsLen known q + 1).sum

theorem readsCost_append (known : eval.given.KnownPaths) (a b : List Usize) :
    readsCost known (a ++ b) = readsCost known a + readsCost known b := by
  simp [readsCost]

theorem readsCost_cons (known : eval.given.KnownPaths) (q : Usize) (qs : List Usize) :
    readsCost known (q :: qs) = readsLen known q + 1 + readsCost known qs := by
  simp [readsCost]

/-- What a check of the room for the places read gives, from the places counted before. -/
def ReadsRoomPost (before cost : Nat) (r : core.result.Result Usize eval.storage.Stop) : Prop :=
  match r with
  | .Ok t => t.val = before + cost ∧ t.val ≤ stepRoom
  | .Err s => s = .Index ∧ stepRoom < before + cost

theorem amount_reads_room_loop_spec (known : eval.given.KnownPaths)
    (fs : alloc.vec.Vec eval.request.ReqFactor)
    (hof : ∀ f ∈ fs.val, ∃ kp, eval.given.KnownPaths.of known f.path = ok kp) (before : Usize)
    (hb : before.val ≤ stepRoom) :
    eval.paths.amount_reads_room_loop known before fs 0#usize ⦃ r =>
      ReadsRoomPost before.val (readsCost known (fs.val.map (·.path))) r ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.paths.amount_reads_room_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧ q.1.val ≤ stepRoom ∧
      q.1.val + readsCost known ((fs.val.drop q.2.val).map (·.path)) =
        before.val + readsCost known (fs.val.map (·.path)))
  · rintro ⟨total, k⟩ ⟨hk, ht, hsum⟩
    simp only at hk ht hsum ⊢
    unfold eval.paths.amount_reads_room_loop.body
    by_cases hlt : k < alloc.vec.Vec.len fs
    · have hkl : k.val < fs.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      have hidx : fs.val[k.val]? = some fs.val[k.val] := List.getElem?_eq_getElem hkl
      rw [scan_vec_index_ok _ _ _ hidx]
      simp only [bind_ok]
      obtain ⟨kp, hkp⟩ := hof _ (List.getElem_mem hkl)
      rw [hkp]
      simp only [bind_ok]
      have hrl : readsLen known fs.val[k.val].path = kp.reads.val.length := readsLen_of hkp
      have hlen : (alloc.vec.Vec.len kp.reads).val = kp.reads.val.length :=
        alloc.vec.Vec.len_val _
      rw [List.drop_eq_getElem_cons hkl, List.map_cons, readsCost_cons, hrl] at hsum
      refine spec_bind (step_room_spec _) ?_
      intro r1 h1
      cases r1 with
      | Err s =>
        have hpost : ReadsRoomPost before.val (readsCost known (fs.val.map (·.path)))
            (.Err s) := ⟨h1.1, by have := h1.2; omega⟩
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using hpost
      | Ok u =>
        simp only at h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨i1, hi1⟩
        step as ⟨t1, ht1⟩
        refine spec_bind (step_room_spec _) ?_
        intro r2 h2
        cases r2 with
        | Err s =>
          have hpost : ReadsRoomPost before.val (readsCost known (fs.val.map (·.path)))
              (.Err s) := ⟨h2.1, by have := h2.2; omega⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hpost
        | Ok u2 =>
          simp only at h2
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hk1]
          omega
    · simp only [hlt, ite_false, spec_ok]
      have hil : fs.val.length ≤ k.val := by simpa using hlt
      rw [List.drop_eq_nil_of_le hil] at hsum
      simp only [List.map_nil, readsCost, List.sum_nil, Nat.add_zero] at hsum
      exact ⟨by simpa [readsCost] using hsum, ht⟩
  · exact ⟨by simp, hb, by simp⟩

/-- `amount_reads_room`: the places read on the paths of the units of an amount, added to those
counted before. -/
theorem amount_reads_room_spec (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (a : Usize) {rvR : eval.request.ReqVal} (hid : ctx.request.values.val[a.val]? = some rvR)
    (hof : ∀ q ∈ amountIds ctx.request.values.val a, ∃ kp,
      eval.given.KnownPaths.of known q = ok kp) (before : Usize)
    (hb : before.val ≤ stepRoom) :
    eval.paths.amount_reads_room ctx known a before ⦃ r =>
      ReadsRoomPost before.val (readsCost known (amountIds ctx.request.values.val a)) r ⦄ := by
  unfold eval.paths.amount_reads_room
  rw [scan_vec_index_ok _ _ _ hid]
  simp only [bind_ok]
  simp only [amountIds, hid] at hof ⊢
  cases rvR with
  | Amount r fs =>
    simp only at hof ⊢
    exact amount_reads_room_loop_spec known fs (fun f hf => hof _ (List.mem_map_of_mem hf))
      before hb
  | _ => simp only [spec_ok]; exact ⟨by simp [readsCost], hb⟩

/-- `reads_room` of the amounts `am`: it stops when the places read on the paths of their units
are more than a 64th of the indices. -/
theorem reads_room_loop_spec (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (am : alloc.vec.Vec Usize)
    (hid : ∀ a ∈ am.val, ∃ rvR, ctx.request.values.val[a.val]? = some rvR)
    (hof : ∀ q ∈ am.val.flatMap (amountIds ctx.request.values.val), ∃ kp,
      eval.given.KnownPaths.of known q = ok kp) :
    eval.paths.reads_room_loop ctx.program ctx.annotations ctx.tables ctx.request known (alloc.vec.Vec.deref am)
      0#usize 0#usize ⦃ r => match r with
      | .Ok _ => readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) ≤
          stepRoom
      | .Err s => s = .Index ∧ stepRoom <
          readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) ⦄ := by
  have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx :=
    rfl
  unfold eval.paths.reads_room_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => am.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ am.val.length ∧ q.1.val ≤ stepRoom ∧
      q.1.val = readsCost known
        ((am.val.take q.2.val).flatMap (amountIds ctx.request.values.val)))
  · rintro ⟨total, i⟩ ⟨hi, ht, hsum⟩
    simp only at hi ht hsum ⊢
    unfold eval.paths.reads_room_loop.body
    by_cases hlt : i < Slice.len (alloc.vec.Vec.deref am)
    · have hil : i.val < am.val.length := by simpa using hlt
      simp only [hlt, ite_true, hctx]
      have hidx : am.val[i.val]? = some am.val[i.val] := List.getElem?_eq_getElem hil
      have get : Slice.index_usize (alloc.vec.Vec.deref am) i = ok am.val[i.val] :=
        Lemma.Link.HeapSpec.slice_index_ok (by simp [alloc.vec.Vec.deref])
      rw [get]
      simp only [bind_ok]
      obtain ⟨rvR, hrv⟩ := hid _ (List.getElem_mem hil)
      have hsplit : am.val.flatMap (amountIds ctx.request.values.val) =
          (am.val.take i.val).flatMap (amountIds ctx.request.values.val) ++
            (amountIds ctx.request.values.val am.val[i.val] ++
              (am.val.drop (i.val + 1)).flatMap (amountIds ctx.request.values.val)) := by
        conv_lhs => rw [← List.take_append_drop i.val am.val]
        rw [List.flatMap_append, List.drop_eq_getElem_cons hil, List.flatMap_cons]
      refine spec_bind (amount_reads_room_spec ctx known _ hrv (fun q hq => hof q (by
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_append_left _ hq))) total ht) ?_
      intro r1 h1
      have htake : readsCost known
          ((am.val.take (i.val + 1)).flatMap (amountIds ctx.request.values.val)) =
          total.val + readsCost known (amountIds ctx.request.values.val am.val[i.val]) := by
        rw [flatMap_take_succ _ _ hil, readsCost_append, hsum]
      have hle : readsCost known
          ((am.val.take (i.val + 1)).flatMap (amountIds ctx.request.values.val)) ≤
          readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) := by
        rw [htake, hsplit, readsCost_append, readsCost_append, hsum]
        omega
      cases r1 with
      | Err s =>
        have hpost : s = eval.storage.Stop.Index ∧ stepRoom <
            readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) :=
          ⟨h1.1, by have := h1.2; omega⟩
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using hpost
      | Ok t =>
        obtain ⟨h1a, h1b⟩ := h1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, h1b, ?_, by omega⟩
        rw [hi1, htake]
        exact h1a
    · simp only [hlt, ite_false, spec_ok]
      have hil : am.val.length ≤ i.val := by simpa using hlt
      rw [List.take_of_length_le hil] at hsum
      rw [← hsum]
      exact ht
  · exact ⟨by simp, by simp, by simp [readsCost]⟩

/-! ## The room of the rule -/

theorem itemPaths_length (x : ReqVal) : (itemPaths x).length = itemUnits x := by
  cases x <;> simp [itemPaths, itemUnits, Lemma.Link.amountPaths_length]

/-- A value names fewer units than it costs. -/
theorem pathsRead_length_le_cost (rv : ReqVal) : rv.pathsRead.length ≤ rv.cost := by
  cases rv with
  | list items =>
    rw [gvr_paths_length]
    have := itemUnits_sum_le_costs items
    simp only [ReqVal.cost]
    omega
  | bool b => exact (itemPaths_length (ReqVal.bool b)).trans_le (itemUnits_le_cost _)
  | num q => exact (itemPaths_length (ReqVal.num q)).trans_le (itemUnits_le_cost _)
  | text s => exact (itemPaths_length (ReqVal.text s)).trans_le (itemUnits_le_cost _)
  | amount n fs => exact (itemPaths_length (ReqVal.amount n fs)).trans_le (itemUnits_le_cost _)
  | ratio n u => exact (itemPaths_length (ReqVal.ratio n u)).trans_le (itemUnits_le_cost _)
  | range a b => exact (itemPaths_length (ReqVal.range a b)).trans_le (itemUnits_le_cost _)
  | rows n => exact (itemPaths_length (ReqVal.rows n)).trans_le (itemUnits_le_cost _)

theorem forall₂_mem_both {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      List.Forall₂ (fun x y => R x y ∧ x ∈ xs ∧ y ∈ ys) xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons ⟨h, List.mem_cons_self, List.mem_cons_self⟩
      ((forall₂_mem_both hr).imp fun _ _ h =>
        ⟨h.1, List.mem_cons_of_mem _ h.2.1, List.mem_cons_of_mem _ h.2.2⟩)

/-- What is known of a path of a unit of a value. -/
theorem KnownFull.of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {F : Prop} {known : eval.given.KnownPaths} {rv : ReqVal} (hw : WfHeap nodes heap)
    (h : KnownFull nodes heap c M F known rv) {q : Usize} {k : Key}
    (hp : PathRep heap q.val k) (hk : k ∈ rv.pathsRead) :
    ∃ kp, eval.given.KnownPaths.of known q = ok kp ∧ KnownLen c M k kp.reads.val.length ∧
      (¬ F → kp.reads.val.length = 0) := by
  obtain ⟨q', i, kp, hq', hget, hkp, -, hlen, h0⟩ := h k hk
  obtain rfl : q' = q := UScalar.eq_of_val_eq (given_pathRep_inj hw hq' hp)
  refine ⟨kp, ?_, hlen, h0⟩
  unfold eval.given.KnownPaths.of
  rw [hget]
  simp only [bind_ok]
  exact HeapSpec.vec_index_ok hkp

/-- The measured path lengths accepted by the machine room check. -/
def ReadBudget (h : eval.heap.Heap) (kn : eval.given.KnownPaths) (value : ReqVal) : Prop :=
  ∃ ns, List.Forall₂ (KnownReads h kn) value.pathsRead ns ∧ ns.sum ≤ stepRoom

theorem ReadBudget.room {h : eval.heap.Heap} {kn : eval.given.KnownPaths} {value : ReqVal}
    (b : ReadBudget h kn value) : KnownReadsRoom h kn value := by
  obtain ⟨ns,paths,cost⟩ := b
  exact ⟨ns,paths,by omega⟩

/-- `reads_room` for the supplied value of a `given`: one step can hold the places read on the
paths that the value names (`KnownReadsRoom`), or the rule of the `given` reads more places than a
64th of the indices, with what the value costs. -/
theorem reads_room_budget {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {M M' : Memo}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) {rvu : Usize} {rv : ReqVal}
    (hrv : ReqValRep ctx.request.values.val heap rvu.val rv) (hsr : ReqStepRoom rv)
    {supplied : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok supplied)
    {F : Prop} {known : eval.given.KnownPaths}
    (hK : KnownFull ctx.program.exprs.nodes.val heap c M F known rv) (hle : M.Le M')
    {refReads : List Place}
    (href : F → ∀ ns, List.Forall₂ (KnownLen c M') rv.pathsRead ns → ns.sum ≤ refReads.length) :
    ∃ r, eval.paths.reads_room ctx known (alloc.vec.Vec.deref supplied) = ok r ∧ match r with
      | .Ok _ => ReadBudget heap known rv
      | .Err s => s = .Index ∧ stepRoom < refReads.length + rv.cost := by
  obtain ⟨am, hame, ys, ham, hys⟩ := Lemma.Link.s1_spec_exists (amounts_spec hrv hsr)
  rw [hame] at collected
  have same := ok_injective collected
  subst supplied
  have hids := amountIds_flat ham
  rw [hys] at hids
  have hboth := forall₂_mem_both hids
  have hof : ∀ q ∈ am.val.flatMap (amountIds ctx.request.values.val), ∃ kp,
      eval.given.KnownPaths.of known q = ok kp := by
    intro q hq
    obtain ⟨k, hk, hp⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hids hq
    obtain ⟨kp, hkp, -⟩ := hK.of hw hp hk
    exact ⟨kp, hkp⟩
  have hid : ∀ a ∈ am.val, ∃ rvR, ctx.request.values.val[a.val]? = some rvR := by
    intro a ha
    obtain ⟨y, -, hy⟩ := Lemma.Link.QuerySearch.forall₂_mem_left ham ha
    obtain ⟨r, hr, -⟩ := rep_isAmount hy.1
    exact ⟨r, hr⟩
  obtain ⟨r, hre, hr⟩ := Lemma.Link.s1_spec_exists (reads_room_loop_spec ctx known am hid hof)
  refine ⟨r, hre, ?_⟩
  -- the places counted are those read on the paths, and one more for each
  have hcost : readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) =
      ((am.val.flatMap (amountIds ctx.request.values.val)).map (readsLen known)).sum +
        rv.pathsRead.length := by
    rw [← hids.length_eq]
    generalize am.val.flatMap (amountIds ctx.request.values.val) = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [readsCost_cons, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  cases r with
  | Ok u =>
    simp only at hr ⊢
    refine ⟨(am.val.flatMap (amountIds ctx.request.values.val)).map
      (fun q => readsLen known q + 1), ?_, ?_⟩
    · rw [List.forall₂_map_right_iff]
      refine hboth.flip.imp ?_
      rintro k q ⟨hp, -, hk⟩
      obtain ⟨kp, hkp, -⟩ := hK.of hw hp hk
      exact ⟨q, kp, hp, hkp, by rw [readsLen_of hkp]⟩
    · have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      have : readsCost known (am.val.flatMap (amountIds ctx.request.values.val)) =
          ((am.val.flatMap (amountIds ctx.request.values.val)).map
            (fun q => readsLen known q + 1)).sum := rfl
      omega
  | Err s =>
    simp only at hr ⊢
    refine ⟨hr.1, lt_of_lt_of_le hr.2 ?_⟩
    rw [hcost]
    have hlen := pathsRead_length_le_cost rv
    have hsum : ((am.val.flatMap (amountIds ctx.request.values.val)).map
        (readsLen known)).sum ≤ refReads.length := by
      by_cases hF : F
      · refine href hF _ ?_
        rw [List.forall₂_map_right_iff]
        refine hboth.flip.imp ?_
        rintro k q ⟨hp, -, hk⟩
        obtain ⟨kp, hkp, hl, -⟩ := hK.of hw hp hk
        rw [readsLen_of hkp]
        exact hl.mono hle
      · have hz : ∀ q ∈ am.val.flatMap (amountIds ctx.request.values.val),
            readsLen known q = 0 := by
          intro q hq
          obtain ⟨k, hk, hp⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hids hq
          obtain ⟨kp, hkp, -, h0⟩ := hK.of hw hp hk
          rw [readsLen_of hkp]
          exact h0 hF
        have : ((am.val.flatMap (amountIds ctx.request.values.val)).map
            (readsLen known)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact hz q hq
        omega
    omega

theorem reads_room_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {M M' : Memo}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) {rvu : Usize} {rv : ReqVal}
    (hrv : ReqValRep ctx.request.values.val heap rvu.val rv) (hsr : ReqStepRoom rv)
    {supplied : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok supplied)
    {F : Prop} {known : eval.given.KnownPaths}
    (hK : KnownFull ctx.program.exprs.nodes.val heap c M F known rv) (hle : M.Le M')
    {refReads : List Place}
    (href : F → ∀ ns, List.Forall₂ (KnownLen c M') rv.pathsRead ns → ns.sum ≤ refReads.length) :
    ∃ r, eval.paths.reads_room ctx known (alloc.vec.Vec.deref supplied) = ok r ∧ match r with
      | .Ok _ => KnownReadsRoom heap known rv
      | .Err s => s = .Index ∧ stepRoom < refReads.length + rv.cost := by
  obtain ⟨r,call,post⟩ := reads_room_budget hw hrv hsr collected hK hle href
  refine ⟨r,call,?_⟩
  cases r with
  | Err reason => exact post
  | Ok u =>
    exact ReadBudget.room post

end Lemma.Machine
