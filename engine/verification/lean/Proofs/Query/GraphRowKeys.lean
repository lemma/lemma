module
public import Proofs.Query.ReqValSize
public import Proofs.Paths.At
public import Proofs.Machine.PlaceRoom
import all Aeneas.Std.Core.Core
public import Aeneas.Std.Primitives
public import Proofs.Plan.MeasuresBuiltin
public import Proofs.Machine.ExplainWalk
import all Aeneas.Data.List.List

/-! The row keys of a request value in `engine/src/core/eval/query/graph.rs` (`push_row_keys`,
`factor_row_keys`, `push_items_back`, `row_keys`). A row key is the key of a list that a path of an
amount passes through a row of (`RowPre`, `rowKey_iff`). The paths read are held in an index of
seen paths; a row key of a path held before is not given again (`SeenRow`). The stack of the values
still to read stops for the indices when it has no room. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open plan.occurrences.Direct.Insts

open Lemma.Ir Lemma.Link Lemma.Link.HeapSpec Lemma.Link.PathsSpec Lemma.Link.QueryWorld

/-! ## Row keys -/

/-- The key `k` of a list that the key `κ` passes through a row of. -/
def RowPre (κ k : Key) : Prop :=
  ∃ q l j rest, κ = q ++ [.label l, .position j] ++ rest ∧ k = q ++ [.label l]

theorem RowPre.of_prefix {κ κ' k : Key} (h : RowPre κ k) (hp : κ <+: κ') : RowPre κ' k := by
  obtain ⟨q, l, j, rest, rfl, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hp
  exact ⟨q, l, j, rest ++ t, by simp, rfl⟩

theorem RowPre.ne_nil {κ k : Key} (h : RowPre κ k) : k ≠ [] := by
  obtain ⟨q, l, j, rest, -, rfl⟩ := h
  simp

theorem RowPre.nil {k : Key} : ¬ RowPre [] k := by
  rintro ⟨q, l, j, rest, h, -⟩
  have := congrArg List.length h
  simp at this

/-- The row keys of a value are those of the paths of the factors it names. -/
theorem rowKey_iff {RV : ReqVal} {k : Key} :
    ReqVal.RowKey RV k ↔ ∃ f, RV.Names f ∧ RowPre f.1 k := by
  constructor
  · intro h
    induction h with
    | amount hf hq => exact ⟨_, .amount hf, _, _, _, _, hq, rfl⟩
    | rangeLo _ ih => obtain ⟨f, hn, hr⟩ := ih; exact ⟨f, .rangeLo hn, hr⟩
    | rangeHi _ ih => obtain ⟨f, hn, hr⟩ := ih; exact ⟨f, .rangeHi hn, hr⟩
    | item hx _ ih => obtain ⟨f, hn, hr⟩ := ih; exact ⟨f, .item hx hn, hr⟩
  · rintro ⟨f, hn, q, l, j, rest, hq, rfl⟩
    induction hn with
    | amount hf => exact .amount hf hq
    | rangeLo _ ih => exact .rangeLo (ih hq)
    | rangeHi _ ih => exact .rangeHi (ih hq)
    | item hx _ ih => exact .item hx (ih hq)

/-- A path of a cell that pushes a part: a key and the part after it. -/
theorem pathRep_push_inv {heap : eval.heap.Heap} {i : Nat} {k : Key} {p : Usize}
    {s : eval.heap.Seg} (h : PathRep heap i k) (hc : heap.cells.val[i]? = some (.PathPush p s)) :
    ∃ k' g, k = k' ++ [g] ∧ PathRep heap p.val k' ∧ SegRep s g := by
  cases h with
  | nil h0 => rw [h0] at hc; cases hc
  | push h1 hp hs => rw [h1] at hc; cases hc; exact ⟨_, _, rfl, hp, hs⟩

/-- Some path of `S` passes through a row of the list at `k`. -/
def SeenRow (heap : eval.heap.Heap) (S : List Usize) (k : Key) : Prop :=
  ∃ p ∈ S, ∃ κ, PathRep heap p.val κ ∧ RowPre κ k

/-- The paths held have room: distinct paths of the heap. -/
theorem held_room {heap : eval.heap.Heap} {m : List (Usize × Usize)} (hn : (m.map (·.1)).Nodup)
    (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ) : m.length ≤ heap.cells.val.length := by
  have := held_length_le hn (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨κ, hκ⟩ := hm q hq
    exact hκ.lt)
  simpa using this

/-! ## `push_row_keys` -/

section Push

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- `seen.insert(0, 0, 0)`: the empty path is held, at most once more. -/
theorem insert_zero_spec {seen : eval.paths.PathIndex}
    {m : List (Usize × Usize)} (hs : IxMap seen m) (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ)
    (hroom : heap.cells.val.length ≤ heapRoom) :
    eval.paths.PathIndex.insert seen 0#usize 0#usize 0#usize ⦃ r =>
      ∃ e : List (Usize × Usize), IxMap r.2 (m ++ e) ∧ (∀ q ∈ e, q.1 = 0#usize) ∧
        0#usize ∈ (m ++ e).map (·.1) ⦄ := by
  by_cases h0 : 0#usize ∈ m.map (·.1)
  · refine spec_mono (ix_insert_map_held hs 0#usize 0#usize h0) ?_
    rintro ⟨b, seen1⟩ ⟨-, rfl⟩
    exact ⟨[], by simpa using hs, by simp, by simpa using h0⟩
  · have hl := held_room hs.nodup hm
    have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
    refine spec_mono (ix_insert_map hs 0#usize 0#usize h0 (by omega)) ?_
    rintro ⟨b, seen1⟩ ⟨-, h1⟩
    exact ⟨[(0#usize, 0#usize)], h1, by simp, by simp⟩

/-- What the loop of `push_row_keys` keeps after the steps from `i` on: the index holds their paths,
and the keys of the rows that they pass through were added. -/
def PushInv (heap : eval.heap.Heap) (κ : Key) (steps : List (Usize × Usize × eval.heap.Seg))
    (m1 : List (Usize × Usize)) (out0 : List Usize)
    (q : eval.paths.PathIndex × alloc.vec.Vec Usize × Usize) : Prop :=
  q.2.2.val ≤ steps.length ∧
  IxMap q.1 (m1 ++ ((steps.drop q.2.2.val).reverse.map fun st => (st.1, 0#usize))) ∧
  ∃ add, q.2.1.val = out0 ++ add ∧ add.length ≤ steps.length - q.2.2.val ∧
    (∀ id ∈ add, ∃ k, PathRep heap id.val k ∧ RowPre κ k) ∧
    ∀ qq l j rest, κ = qq ++ [.label l, .position j] ++ rest → q.2.2.val ≤ rest.length →
      rest.length < steps.length → ∃ id ∈ add, PathRep heap id.val (qq ++ [.label l])

theorem segRep_position {u : Usize} {g : Segment} (h : SegRep (.Position u) g) :
    ∃ j, g = .position j := by
  cases g with
  | label _ => exact h.elim
  | application _ => exact h.elim
  | position j => exact ⟨j, rfl⟩

theorem segRep_label_inv {s : eval.heap.Seg} {l : Nat} (h : SegRep s (.label l)) :
    ∃ u, s = .Label u := by
  cases s with
  | Label u => exact ⟨u, rfl⟩
  | Application _ => exact h.elim
  | Position _ => exact h.elim

theorem segRep_label {u : Usize} {g : Segment} (h : SegRep (.Label u) g) :
    ∃ l, g = .label l := by
  cases g with
  | label l => exact ⟨l, rfl⟩
  | application _ => exact h.elim
  | position _ => exact h.elim

/-- The part at `κ.length - (t + 1)` of `κ`, between `κ.take (κ.length - (t + 1))` and the rest. -/
theorem split_at_step {κ : Key} {t : Nat} {g : Segment} (ht : t < κ.length)
    (hg : κ[κ.length - (t + 1)]? = some g) :
    κ = κ.take (κ.length - (t + 1)) ++ [g] ++ κ.drop (κ.length - t) ∧
      (κ.drop (κ.length - t)).length = t := by
  have hlt : κ.length - (t + 1) < κ.length := (List.getElem?_eq_some_iff.mp hg).1
  have e1 : κ.length - t = κ.length - (t + 1) + 1 := by omega
  refine ⟨?_, by simp; omega⟩
  rw [e1, List.append_assoc]
  conv_lhs => rw [← List.take_append_drop (κ.length - (t + 1)) κ]
  congr 1
  rw [List.drop_eq_getElem_cons hlt]
  simp only [List.singleton_append]
  congr 1
  exact (List.getElem?_eq_some_iff.mp hg).2

theorem push_loop_spec {κ : Key}
    (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) (hway : WayRep heap κ steps.val)
    {m1 : List (Usize × Usize)} (hm1 : ∀ q ∈ m1, ∃ κ, PathRep heap q.1.val κ)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ m1.map (·.1)) (out0 : List Usize)
    (hout : out0.length ≤ m1.length) (hroom : heap.cells.val.length ≤ heapRoom)
    (seen : eval.paths.PathIndex) (out : alloc.vec.Vec Usize) (i : Usize)
    (hI : PushInv heap κ steps.val m1 out0 (seen, out, i)) :
    eval.query.graph.try_push_row_keys_loop
      Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _) heap seen out () steps i ⦃ r =>
      r.1 = .Ok () ∧ PushInv heap κ steps.val m1 out0 (r.2.1, r.2.2.1, 0#usize) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  unfold eval.query.graph.try_push_row_keys_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.paths.PathIndex × alloc.vec.Vec Usize × Unit × Usize => q.2.2.2.val)
    (inv := fun q => PushInv heap κ steps.val m1 out0 (q.1,q.2.1,q.2.2.2))
  · rintro ⟨sn, o, ⟨⟩, j⟩ ⟨hj, hix, add, ho, hadd, hsound, hcomp⟩
    dsimp only at hj hix ho hadd hsound hcomp ⊢
    unfold eval.query.graph.try_push_row_keys_loop.body
    by_cases hpos : j > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < j.val := by simpa using hpos
      obtain ⟨j1, hj1e, hj1v⟩ := usize_sub_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val - 1 := by simpa using hj1v
      rw [hj1e, bind_ok]
      have hlt : j1.val < steps.val.length := by omega
      obtain ⟨⟨p, before, s⟩, hst⟩ : ∃ st, steps.val[j1.val]? = some st :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [vec_index_ok hst, bind_ok]
      obtain ⟨hpk, hbk, hcell, ⟨g, hg, hsg⟩, hbl, -⟩ := hway.2 j1.val _ hst
      dsimp only at hpk hbk hcell hsg hbl
      -- the path of the step is new
      have hdrop : steps.val.drop j1.val = (p, before, s) :: steps.val.drop j.val := by
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
        · exact (List.getElem?_eq_some_iff.mp hst).2
        · congr 1; omega
      have hpnew : p ∉ (m1 ++ ((steps.val.drop j.val).reverse.map fun st => (st.1, 0#usize))).map
          (·.1) := by
        intro hp
        rw [List.map_append, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hnot _ (List.mem_of_getElem? hst) hp
        · simp only [List.map_map, List.map_reverse, List.mem_reverse, List.mem_map,
            Function.comp_def] at hp
          obtain ⟨st', hst', hpe⟩ := hp
          obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hst'
          rw [List.getElem?_drop] at hk'
          exact hway.ne (i := j1.val) (j := j.val + k') (by omega) hst hk' hpe
      have hall : ∀ q ∈ m1 ++ ((steps.val.drop j.val).reverse.map fun st => (st.1, 0#usize)),
          ∃ κ, PathRep heap q.1.val κ := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hm1 q hq
        · simp only [List.mem_map, List.mem_reverse] at hq
          obtain ⟨st', hst', rfl⟩ := hq
          obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hst'
          rw [List.getElem?_drop] at hk'
          exact ⟨_, (hway.2 _ _ hk').1⟩
      have hlen := held_room hix.nodup hall
      simp only [Lemma_irEvalPathsPathBuffer.register, Std.bind_assoc]
      refine spec_bind (ix_insert_map hix p 0#usize hpnew (by omega)) ?_
      rintro ⟨b0, sn1⟩ ⟨-, hix1⟩
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      have hix1' : IxMap sn1 (m1 ++ ((steps.val.drop j1.val).reverse.map
          fun st => (st.1, 0#usize))) := by
        rw [hdrop]; simpa using hix1
      have hall1 : (m1 ++ ((steps.val.drop j.val).reverse.map fun st => (st.1, 0#usize)) ++
          [(p, 0#usize)]).length ≤ heap.cells.val.length := by
        refine held_room hix1.nodup ?_
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hall q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, hpk⟩
      have hlenS : ((steps.val.drop j.val).reverse.map fun st => (st.1, 0#usize)).length =
          steps.val.length - j.val := by simp
      -- the step at `j1`: `t = j1`
      have hsplit := split_at_step (t := j1.val) (by have := hway.1; omega) hg
      -- the rows whose position is the part of this step
      have hrow : ∀ qq l jj rest, κ = qq ++ [.label l, .position jj] ++ rest →
          rest.length = j1.val → (∃ u, s = .Position u) ∧
            PathRep heap before.val (qq ++ [.label l]) := by
        intro qq l jj rest hk hr
        have hkl : κ.length = qq.length + 2 + rest.length := by rw [hk]; simp; omega
        have hkt : κ.take (κ.length - (j1.val + 1)) = qq ++ [.label l] := by
          rw [show κ.length - (j1.val + 1) = qq.length + 1 by omega, hk]
          simp [List.take_append]
        have hgk : g = .position jj := by
          have : κ[κ.length - (j1.val + 1)]? = some (.position jj) := by
            rw [show κ.length - (j1.val + 1) = qq.length + 1 by omega, hk]
            simp
          rw [hg] at this
          exact Option.some.inj this
        subst hgk
        refine ⟨?_, by rw [← hkt]; exact hbk⟩
        cases s with
        | Label _ => exact hsg.elim
        | Application _ => exact hsg.elim
        | Position u => exact ⟨u, rfl⟩
      -- the state after the step, with what it added
      have mk : ∀ (o' : alloc.vec.Vec Usize) (add' : List Usize), o'.val = out0 ++ add' →
          add'.length ≤ steps.val.length - j1.val →
          (∀ id ∈ add', ∃ k, PathRep heap id.val k ∧ RowPre κ k) →
          (∀ qq l jj rest, κ = qq ++ [.label l, .position jj] ++ rest → j1.val ≤ rest.length →
            rest.length < steps.val.length → ∃ id ∈ add', PathRep heap id.val (qq ++ [.label l])) →
          PushInv heap κ steps.val m1 out0 (sn1, o', j1) ∧ j1.val < j.val :=
        fun o' add' h1 h2 h3 h4 => ⟨⟨by dsimp only; omega, hix1', add', h1, h2, h3, h4⟩, by omega⟩
      -- without a row whose position is the part of this step, nothing is added
      have hkeep : (∀ qq l jj rest, κ = qq ++ [.label l, .position jj] ++ rest →
          rest.length = j1.val → False) →
          PushInv heap κ steps.val m1 out0 (sn1, o, j1) ∧ j1.val < j.val := fun hno =>
        mk o add ho (by omega) hsound fun qq l jj rest hk hr1 hr2 => by
          rcases Nat.lt_or_ge rest.length j.val with hlt' | hge
          · exact (hno qq l jj rest hk (by omega)).elim
          · exact hcomp qq l jj rest hk hge hr2
      cases s with
      | Label u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact hkeep fun qq l jj rest hk hr => by
          obtain ⟨⟨u', hu'⟩, -⟩ := hrow qq l jj rest hk hr
          cases hu'
      | Application u =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact hkeep fun qq l jj rest hk hr => by
          obtain ⟨⟨u', hu'⟩, -⟩ := hrow qq l jj rest hk hr
          cases hu'
      | Position u =>
        simp only [bind_ok, ↓reduceIte]
        obtain ⟨cb, hcb⟩ : ∃ cb, heap.cells.val[before.val]? = some cb :=
          ⟨_, List.getElem?_eq_getElem hbk.lt⟩
        rw [vec_index_ok hcb, bind_ok]
        -- a row at this step: the cell before is a push of a label
        have hlab : ∀ qq l jj rest, κ = qq ++ [.label l, .position jj] ++ rest →
            rest.length = j1.val → ∃ p' u', cb = .PathPush p' (.Label u') := by
          intro qq l jj rest hk hr
          obtain ⟨-, hb⟩ := hrow qq l jj rest hk hr
          obtain ⟨p', s', hc', -, hs'⟩ := Lemma.Link.Encode.pathRep_snoc_inv hb
          rw [hcb] at hc'
          cases hc'
          obtain ⟨u', rfl⟩ := segRep_label_inv hs'
          exact ⟨p', u', rfl⟩
        cases cb
        case PathPush pb sb =>
          cases sb
          case Label lb =>
            simp only [bind_ok, ↓reduceIte]
            have hol : o.val.length < Usize.max := by
              have : o.val.length ≤ out0.length + (steps.val.length - j.val) := by
                rw [ho]; simp; omega
              simp only [List.length_append, List.length_singleton, hlenS] at hall1
              omega
            simp only [Lemma_irPlanTypingSlot.store, Std.bind_assoc]
            refine spec_bind (alloc.vec.Vec.push_spec o before (by omega)) ?_
            intro o1 ho1
            simp only [uncurry, bind_ok]
            simp only [spec_ok]
            -- the key of `before` is a row key of `κ`
            obtain ⟨k'', g'', hk'', -, hs''⟩ := pathRep_push_inv hbk hcb
            obtain ⟨l'', rfl⟩ := segRep_label hs''
            obtain ⟨jj, rfl⟩ := segRep_position hsg
            have hrowk : RowPre κ (κ.take (κ.length - (j1.val + 1))) := by
              refine ⟨k'', l'', jj, κ.drop (κ.length - j1.val), ?_, hk''⟩
              have h := hsplit.1
              rw [hk''] at h
              simpa using h
            refine mk o1 (add ++ [before]) (by rw [ho1, ho]; simp) (by simp; omega)
              (fun id hid => ?_) (fun qq l jj' rest hk hr1 hr2 => ?_)
            · rcases List.mem_append.mp hid with hid | hid
              · exact hsound id hid
              · simp only [List.mem_singleton] at hid
                subst hid
                exact ⟨_, hbk, hrowk⟩
            · rcases Nat.lt_or_ge rest.length j.val with hlt' | hge
              · have hr : rest.length = j1.val := by omega
                obtain ⟨-, hb⟩ := hrow qq l jj' rest hk hr
                exact ⟨before, by simp, hb⟩
              · obtain ⟨id, hid, hr⟩ := hcomp qq l jj' rest hk hge hr2
                exact ⟨id, List.mem_append_left _ hid, hr⟩
          all_goals
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
            exact hkeep fun qq l jj rest hk hr => by
              obtain ⟨p', u', h⟩ := hlab qq l jj rest hk hr
              cases h
        all_goals
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact hkeep fun qq l jj rest hk hr => by
            obtain ⟨p', u', h⟩ := hlab qq l jj rest hk hr
            cases h
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hj0 : j = 0#usize := by
        have : ¬ 0 < j.val := by simpa using hpos
        scalar_tac
      subst hj0
      exact ⟨trivial, hj, hix, add, ho, hadd, hsound, hcomp⟩
  · exact hI

/-- **`push_row_keys`**: the keys of the rows that the path passes through, but those of a path
held before; the index holds the path and the paths above it. -/
theorem push_row_keys_spec (hw : WfHeap nodes heap) {seen : eval.paths.PathIndex}
    {m : List (Usize × Usize)} (hs : IxMap seen m)
    (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ) (out : alloc.vec.Vec Usize)
    (hout : out.val.length ≤ m.length) (path : Usize) {κ : Key}
    (hp : PathRep heap path.val κ) (hroom : heap.cells.val.length ≤ heapRoom) :
    eval.query.graph.try_push_row_keys
      Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _) heap path seen out () ⦃ r =>
      r.1 = .Ok () ∧ ∃ m', IxMap r.2.1 (m ++ m') ∧ (∀ q ∈ m', ∃ κq, PathRep heap q.1.val κq ∧ κq <+: κ) ∧
      ∃ add, r.2.2.1.val = out.val ++ add ∧ add.length ≤ m'.length ∧
        (∀ id ∈ add, ∃ k, PathRep heap id.val k ∧ RowPre κ k) ∧
        ∀ k, RowPre κ k → SeenRow heap (m.map (·.1)) k ∨ ∃ id ∈ add, PathRep heap id.val k ⦄ := by
  unfold eval.query.graph.try_push_row_keys
  simp only [Lemma_irEvalPathsPathBuffer.register, Std.bind_assoc]
  refine spec_bind (insert_zero_spec hs hm hroom) ?_
  rintro ⟨b0, seen1⟩ ⟨e, hs1, he, h0⟩
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hm1 : ∀ q ∈ m ++ e, ∃ κ, PathRep heap q.1.val κ := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hm q hq
    · rw [he q hq]; exact ⟨[], PathRep.nil hw.1⟩
  obtain ⟨⟨k0, steps⟩,known,hway,hnot,p0,hp0m,hp0,-⟩ := spec_imp_exists
    (known_above_spec_of hw (· ∈ (m ++ e).map (·.1)) (fun p i => (p, i) ∈ m ++ e)
    (ix_get_map hs1) h0 path κ hp)
  have ha : eval.paths.ascend_to_known Lemma_irEvalPathsPathBuffer heap seen1 0#usize path () =
      ok (.Ok (k0,steps),()) := by
    unfold eval.paths.known_above at known
    obtain ⟨⟨r,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp known
    cases r <;> simp [uncurry] at eq
    subst_vars
    exact run
  simp only [ha, uncurry, bind_ok]
  dsimp only at hway hnot hp0m hp0
  refine spec_mono (push_loop_spec steps hway hm1 hnot out.val (by simp; omega) hroom seen1 out
    (alloc.vec.Vec.len steps) ⟨by simp, by simpa using hs1, [], by simp, by simp, by simp,
      fun qq l j rest _ h1 h2 => by simp at h1; omega⟩) ?_
  rintro ⟨r, sn, o, ⟨⟩⟩ ⟨hr, -, hix, add, ho, hadd, hsound, hcomp⟩
  refine ⟨hr,?_⟩
  dsimp only at hix ho hadd hsound hcomp
  refine ⟨e ++ steps.val.reverse.map (fun st => (st.1, 0#usize)), by simpa using hix, ?_, add,
    ho, ?_, hsound, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [he q hq]; exact ⟨[], PathRep.nil hw.1, List.nil_prefix⟩
    · simp only [List.mem_map, List.mem_reverse] at hq
      obtain ⟨st, hst, rfl⟩ := hq
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hst
      exact ⟨_, (hway.2 _ _ hk').1, List.take_prefix _ _⟩
  · simp; omega
  · intro k hk
    obtain ⟨qq, l, j, rest, hκ, rfl⟩ := hk
    rcases Nat.lt_or_ge rest.length steps.val.length with hlt | hge
    · exact Or.inr (hcomp qq l j rest hκ (Nat.zero_le _) hlt)
    · -- the row is in the part of the key at the path held above
      left
      have hkl : κ.length = qq.length + 2 + rest.length := by rw [hκ]; simp; omega
      have hpre : RowPre (κ.take (κ.length - steps.val.length)) (qq ++ [.label l]) := by
        refine ⟨qq, l, j, rest.take (rest.length - steps.val.length), ?_, rfl⟩
        rw [show κ.length - steps.val.length = qq.length + 2 + (rest.length -
          steps.val.length) by omega, hκ, List.append_assoc, List.take_append,
          List.take_of_length_le (by omega), show qq.length + 2 + (rest.length -
          steps.val.length) - qq.length = (rest.length - steps.val.length) + 1 + 1 by omega]
        simp
      have hp0m' : p0 ∈ (m ++ e).map (·.1) := List.mem_map.mpr ⟨_, hp0m, rfl⟩
      rw [List.map_append, List.mem_append] at hp0m'
      rcases hp0m' with hin | hin
      · exact ⟨p0, hin, _, hp0, hpre⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hin
        rw [he q hq] at hp0
        have := Encode.pathRep_zero hw.1 (by simpa using hp0)
        rw [this] at hpre
        exact (RowPre.nil hpre).elim

end Push

/-! ## `factor_row_keys`, `push_items_back` and `row_keys` -/

section Rows

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem seenRow_split {m m' : List (Usize × Usize)} {k : Key}
    (h : SeenRow heap ((m ++ m').map (·.1)) k) :
    SeenRow heap (m.map (·.1)) k ∨ ∃ q ∈ m', ∃ κq, PathRep heap q.1.val κq ∧ RowPre κq k := by
  obtain ⟨p, hp, κ, hr, hk⟩ := h
  rw [List.map_append, List.mem_append] at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨p, hp, κ, hr, hk⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Or.inr ⟨q, hq, κ, hr, hk⟩

/-- What the loop of `factor_row_keys` keeps after the factors before `i`. -/
def FacInv (heap : eval.heap.Heap) (Fs : List (Key × Nat × Nat × Int))
    (m : List (Usize × Usize)) (out0 : List Usize)
    (q : eval.paths.PathIndex × alloc.vec.Vec Usize × Usize) : Prop :=
  q.2.2.val ≤ Fs.length ∧
  ∃ m', IxMap q.1 (m ++ m') ∧
    (∀ x ∈ m', ∃ κq, PathRep heap x.1.val κq ∧ ∃ f ∈ Fs.take q.2.2.val, κq <+: f.1) ∧
  ∃ add, q.2.1.val = out0 ++ add ∧ add.length ≤ m'.length ∧
    (∀ id ∈ add, ∃ k, PathRep heap id.val k ∧ ∃ f ∈ Fs.take q.2.2.val, RowPre f.1 k) ∧
    ∀ f ∈ Fs.take q.2.2.val, ∀ k, RowPre f.1 k →
      SeenRow heap (m.map (·.1)) k ∨ ∃ id ∈ add, PathRep heap id.val k

/-- **`factor_row_keys`**: `push_row_keys` of the path of every factor. -/
theorem factor_row_keys_spec (hw : WfHeap nodes heap) (fs : Slice eval.request.ReqFactor)
    {Fs : List (Key × Nat × Nat × Int)} (hF : List.Forall₂ (ReqFactorRep heap) fs.val Fs)
    {seen : eval.paths.PathIndex} {m : List (Usize × Usize)} (hs : IxMap seen m)
    (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ) (out : alloc.vec.Vec Usize)
    (hout : out.val.length ≤ m.length) (hroom : heap.cells.val.length ≤ heapRoom) :
    eval.query.graph.try_factor_row_keys
      Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _) heap fs seen out () ⦃ r =>
      r.1 = .Ok () ∧ ∃ i : Usize, i.val = Fs.length ∧ FacInv heap Fs m out.val (r.2.1, r.2.2.1, i) ⦄ := by
  have hlen := hF.length_eq
  unfold eval.query.graph.try_factor_row_keys eval.query.graph.try_factor_row_keys_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.paths.PathIndex × alloc.vec.Vec Usize × Unit × Usize =>
      Fs.length - q.2.2.2.val)
    (inv := fun q => FacInv heap Fs m out.val (q.1,q.2.1,q.2.2.2))
  · rintro ⟨sn, o, ⟨⟩, i⟩ ⟨hi, m', hix, hm', add, ho, hadd, hsound, hcomp⟩
    dsimp only at hi hix hm' ho hadd hsound hcomp ⊢
    unfold eval.query.graph.try_factor_row_keys_loop.body
    by_cases hlt : i < Slice.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < Fs.length := by
        have : i.val < fs.val.length := by simpa using hlt
        omega
      obtain ⟨rf, hrf⟩ : ∃ rf, fs.val[i.val]? = some rf :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [HeapSpec.slice_index_ok hrf, bind_ok]
      obtain ⟨f, hf, hfr⟩ : ∃ f, Fs[i.val]? = some f ∧ ReqFactorRep heap rf f := by
        have := List.forall₂_iff_get.mp hF
        refine ⟨Fs[i.val], List.getElem?_eq_getElem hlt', ?_⟩
        have h2 := this.2 i.val (by omega) hlt'
        simpa [List.getElem?_eq_getElem (show i.val < fs.val.length by omega)] using
          (show rf = fs.val[i.val] from (List.getElem?_eq_some_iff.mp hrf).2.symm) ▸ h2
      have hmm : ∀ q ∈ m ++ m', ∃ κ, PathRep heap q.1.val κ := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hm q hq
        · obtain ⟨κq, hκq, -⟩ := hm' q hq; exact ⟨κq, hκq⟩
      refine spec_bind (push_row_keys_spec hw hix hmm o (by rw [ho]; simp; omega) rf.path
        hfr.1 hroom) ?_
      rintro ⟨r, sn1, o1, ⟨⟩⟩ ⟨hr, m'', hix1, hm'', add'', ho1, hadd'', hsound'', hcomp''⟩
      dsimp only at hr; subst r
      dsimp only at hix1 hm'' ho1 hadd'' hsound'' hcomp''
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨i1, hi1e, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      rw [hi1e, bind_ok, spec_ok]
      have htake : Fs.take i1.val = Fs.take i.val ++ [f] := by
        rw [hi1', List.take_add_one, hf]; rfl
      refine ⟨⟨by dsimp only; omega, m' ++ m'', by simpa using hix1, fun x hx => ?_, add ++ add'',
        by rw [ho1, ho]; simp, by simp; omega, fun id hid => ?_, fun f' hf' k hk => ?_⟩,
        by simp only; omega⟩
      · rw [htake]
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨κq, h1, f'', hf'', h2⟩ := hm' x hx
          exact ⟨κq, h1, f'', List.mem_append_left _ hf'', h2⟩
        · obtain ⟨κq, h1, h2⟩ := hm'' x hx
          exact ⟨κq, h1, f, by simp, h2⟩
      · rw [htake]
        rcases List.mem_append.mp hid with hid | hid
        · obtain ⟨k, h1, f'', hf'', h2⟩ := hsound id hid
          exact ⟨k, h1, f'', List.mem_append_left _ hf'', h2⟩
        · obtain ⟨k, h1, h2⟩ := hsound'' id hid
          exact ⟨k, h1, f, by simp, h2⟩
      · rw [htake] at hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · rcases hcomp f' hf' k hk with h | ⟨id, hid, hr⟩
          · exact Or.inl h
          · exact Or.inr ⟨id, List.mem_append_left _ hid, hr⟩
        · simp only [List.mem_singleton] at hf'
          subst hf'
          rcases hcomp'' k hk with h | ⟨id, hid, hr⟩
          · rcases seenRow_split h with h | ⟨x, hx, κq, hκq, hr⟩
            · exact Or.inl h
            · obtain ⟨κq', hκq', f'', hf'', hpre⟩ := hm' x hx
              obtain rfl := given_pathRep_functional hκq hκq'
              rcases hcomp f'' hf'' k (hr.of_prefix hpre) with h | ⟨id, hid, hr⟩
              · exact Or.inl h
              · exact Or.inr ⟨id, List.mem_append_left _ hid, hr⟩
          · exact Or.inr ⟨id, List.mem_append_right _ hid, hr⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = Fs.length := by
        have : ¬ i.val < fs.val.length := by simpa using hlt
        omega
      exact ⟨trivial, i, hie, hi, m', hix, hm', add, ho, hadd, hsound, hcomp⟩
  · exact ⟨by simp, [], by simpa using hs, by simp, [], by simp, by simp, by simp, by simp⟩

/-- **`push_items_back`**: the items on the stack, the last first, or a stop for the indices. -/
theorem push_items_back_spec (stack : alloc.vec.Vec Usize) (items : Slice Usize) :
    eval.query.graph.try_push_items_back
      (Lemma_irPlanTypingSlot _) stack items () ⦃ r => match r.1 with
      | .Ok _ => r.2.1.val = stack.val ++ items.val.reverse
      | .Err s => s = .Index ∧ heapRoom < stack.val.length + items.val.length ⦄ := by
  unfold eval.query.graph.try_push_items_back eval.query.graph.try_push_items_back_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Unit × Usize => q.2.2.val)
    (inv := fun q => q.2.2.val ≤ items.val.length ∧
      q.1.val ++ (items.val.take q.2.2.val).reverse = stack.val ++ items.val.reverse)
  · rintro ⟨s, ⟨⟩, j⟩ ⟨hj, he⟩
    dsimp only at hj he ⊢
    unfold eval.query.graph.try_push_items_back_loop.body
    by_cases hpos : j > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < j.val := by simpa using hpos
      obtain ⟨j1, hj1e, hj1v⟩ := usize_sub_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val - 1 := by simpa using hj1v
      rw [hj1e, bind_ok]
      refine spec_bind (Machine.room_spec _) ?_
      rintro (u | st) hr
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hlt : j1.val < items.val.length := by omega
        rw [HeapSpec.slice_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
        have hr' : s.val.length ≤ heapRoom := by simpa [alloc.vec.Vec.len] using hr
        have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
        simp only [Lemma_irPlanTypingSlot.store, Std.bind_assoc]
        refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) ?_
        intro s1 hs1
        simp only [uncurry, bind_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hs1, ← he]
        have hj : j.val = j1.val + 1 := by omega
        rw [hj, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.append_assoc]
      · simp only at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using (⟨hr.1, by
            have h1 := hr.2
            have h2 := congrArg List.length he
            simp [alloc.vec.Vec.len, Nat.min_eq_left hj] at h1 h2
            omega⟩ : st = .Index ∧ heapRoom < stack.val.length + items.val.length)
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hj0 : j.val = 0 := by
        have : ¬ 0 < j.val := by simpa using hpos
        omega
      rw [← he, hj0]
      simp
  · exact ⟨by simp, by simp⟩

end Rows

/-! ## `row_keys` -/

section RowKeys

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem rowKey_amount_iff {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {k : Key} :
    ReqVal.RowKey (.amount n fs) k ↔ ∃ f ∈ fs, RowPre f.1 k := by
  rw [rowKey_iff]
  constructor
  · rintro ⟨f, hn, hr⟩
    cases hn with
    | amount hf => exact ⟨f, hf, hr⟩
  · rintro ⟨f, hf, hr⟩
    exact ⟨f, .amount hf, hr⟩

theorem rowKey_range_iff {a b : ReqVal} {k : Key} :
    ReqVal.RowKey (.range a b) k ↔ ReqVal.RowKey a k ∨ ReqVal.RowKey b k := by
  constructor
  · intro h; cases h with
    | rangeLo h => exact .inl h
    | rangeHi h => exact .inr h
  · rintro (h | h)
    · exact .rangeLo h
    · exact .rangeHi h

theorem rowKey_list_iff {items : List ReqVal} {k : Key} :
    ReqVal.RowKey (.list items) k ↔ ∃ x ∈ items, ReqVal.RowKey x k := by
  constructor
  · intro h; cases h with
    | item hx h => exact ⟨_, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact .item hx h

/-- What the loop of `row_keys` keeps: the values on the stack (`St`), whose row keys are row keys
of the value and that cost no more together than the value; the paths held; the row keys added, each a row key of the value; every row key of the
value of a path held before, added, or of a value on the stack; and every row key of a path held
since of a path held before or added. -/
def RkInv (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (RV : ReqVal)
    (m : List (Usize × Usize))
    (q : eval.paths.PathIndex × alloc.vec.Vec Usize × alloc.vec.Vec Usize) : Prop :=
  ∃ St : List ReqVal, List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) q.2.2.val St ∧
  (∀ y ∈ St, ∀ k, ReqVal.RowKey y k → ReqVal.RowKey RV k) ∧ (St.map ReqVal.cost).sum ≤ RV.cost ∧
  ∃ m', IxMap q.1 (m ++ m') ∧ (∀ x ∈ m', ∃ κ, PathRep heap x.1.val κ) ∧
    q.2.1.val.length ≤ m'.length ∧
    (∀ id ∈ q.2.1.val, ∃ k, PathRep heap id.val k ∧ ReqVal.RowKey RV k) ∧
    (∀ k, ReqVal.RowKey RV k → SeenRow heap (m.map (·.1)) k ∨
      (∃ id ∈ q.2.1.val, PathRep heap id.val k) ∨ ∃ y ∈ St, ReqVal.RowKey y k) ∧
    (∀ x ∈ m', ∀ κq, PathRep heap x.1.val κq → ∀ k, RowPre κq k →
      SeenRow heap (m.map (·.1)) k ∨ ∃ id ∈ q.2.1.val, PathRep heap id.val k)

/-- What `row_keys` gives: the row keys of the value but those of a path held before, the paths
held since and their row keys; or a stop for the indices. -/
def RowKeysOut (heap : eval.heap.Heap) (RV : ReqVal) (m : List (Usize × Usize))
    (r : core.result.Result (alloc.vec.Vec Usize) eval.storage.Stop × eval.paths.PathIndex) :
    Prop :=
  match r.1 with
  | .Ok out => ∃ m', IxMap r.2 (m ++ m') ∧ (∀ x ∈ m', ∃ κ, PathRep heap x.1.val κ) ∧
      out.val.length ≤ m'.length ∧
      (∀ id ∈ out.val, ∃ k, PathRep heap id.val k ∧ ReqVal.RowKey RV k) ∧
      (∀ k, ReqVal.RowKey RV k → SeenRow heap (m.map (·.1)) k ∨
        ∃ id ∈ out.val, PathRep heap id.val k) ∧
      (∀ x ∈ m', ∀ κq, PathRep heap x.1.val κq → ∀ k, RowPre κq k →
        SeenRow heap (m.map (·.1)) k ∨ ∃ id ∈ out.val, PathRep heap id.val k)
  | .Err s => s = .Index ∧ heapRoom < RV.cost

/-- A single visit maintains coverage and strictly reduces the pending value cost. -/
theorem row_keys_body (hw : WfHeap nodes heap) (ctx : eval.context.Ctx)
    (hwf : ∀ i v, ctx.request.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i)
    {m : List (Usize × Usize)} (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ)
    {RV : ReqVal} (hroom : heap.cells.val.length ≤ heapRoom)
    (sn : eval.paths.PathIndex) (out st : alloc.vec.Vec Usize) :
    RkInv ctx.request.values.val heap RV m (sn,out,st) →
    eval.query.graph.try_row_keys_loop.body Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) ctx.request heap sn () out st ⦃ r =>
        match r with
        | .done y => RowKeysOut heap RV m (y.1,y.2.1)
        | .cont q => RkInv ctx.request.values.val heap RV m (q.1,q.2.2.1,q.2.2.2) ∧
          (q.2.2.2.val.map fun x => szOf ctx.request.values.val heap x.val).sum <
            (st.val.map fun x => szOf ctx.request.values.val heap x.val).sum ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  set vals := ctx.request.values.val with hvals
  rintro ⟨St, hSt, hsub, hcst, m', hix, hm', hlen, hsound, hcomp, hheld⟩
  dsimp only at hSt hsub hcst hix hm' hlen hsound hcomp hheld ⊢
  have hm0 : (st.val.map fun x => szOf vals heap x.val).sum = (St.map ReqVal.cost).sum :=
    szOf_sum hwf hSt
  unfold eval.query.graph.try_row_keys_loop.body
  have hemp : alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) := rfl
  rw [hemp, bind_ok]
  rcases List.eq_nil_or_concat st.val with hnil | ⟨S, x, hSx⟩
  · have h0 : st.length = 0 := by
      show st.val.length = 0
      rw [hnil]; rfl
    simp only [h0, decide_true, ↓reduceIte, spec_ok]
    rw [hnil] at hSt
    cases hSt
    refine ⟨m', hix, hm', hlen, hsound, fun k hk => ?_, hheld⟩
    rcases hcomp k hk with h | h | ⟨y, hy, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · cases hy
  · rw [List.concat_eq_append] at hSx
    have h0 : ¬ st.length = 0 := by
      show ¬ st.val.length = 0
      rw [hSx]; simp
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hie, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
      (by simp [alloc.vec.Vec.len]; rw [hSx]; simp)
    have hi' : i.val = S.length := by
      simp [alloc.vec.Vec.len] at hiv; rw [hiv, hSx]; simp
    rw [hie, bind_ok]
    have hxi : st.val[i.val]? = some x := by rw [hSx, hi']; simp
    rw [vec_index_ok hxi, bind_ok]
    obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
      (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
    rw [hst1, bind_ok]
    have hst1' : st1.val = S := by
      rw [hst1v, hSx, hi']
      simp [List.resize]
    rw [hSx] at hSt
    obtain ⟨St0, y, rfl, hSt0, hy⟩ := Machine.forall₂_snoc_inv hSt
    have hsum : ((St0 ++ [y]).map ReqVal.cost).sum = (St0.map ReqVal.cost).sum + y.cost := by
      simp
    have hcy := cost_pos y
    rw [hsum] at hcst
    have hSl : S.length ≤ (St0.map ReqVal.cost).sum := by
      rw [hSt0.length_eq]
      clear * -
      induction St0 with
      | nil => simp
      | cons y l ih => have := cost_pos y; simp; omega
    have hyRV : ∀ k, ReqVal.RowKey y k → ReqVal.RowKey RV k := hsub y (by simp)
    have hsub0 : ∀ y' ∈ St0, ∀ k, ReqVal.RowKey y' k → ReqVal.RowKey RV k :=
      fun y' hy' => hsub y' (by simp [hy'])
    -- the measure after `y` is replaced by `Z`
    have hdec : ∀ (st' : alloc.vec.Vec Usize) (Z : List ReqVal),
        List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st'.val (St0 ++ Z) →
        (Z.map ReqVal.cost).sum < y.cost →
        (st'.val.map fun x => szOf vals heap x.val).sum <
          (st.val.map fun x => szOf vals heap x.val).sum := by
      intro st' Z h hz
      rw [szOf_sum hwf h, hm0, hsum]
      simp only [List.map_append, List.sum_append]
      omega
    -- a value without row keys
    have hnone : (∀ k, ¬ ReqVal.RowKey y k) →
        RkInv vals heap RV m (sn, out, st1) ∧
          (st1.val.map fun x => szOf vals heap x.val).sum <
            (st.val.map fun x => szOf vals heap x.val).sum := by
      intro hno
      have hS1 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st1.val
          (St0 ++ []) := by rw [hst1', List.append_nil]; exact hSt0
      refine ⟨⟨St0, by simpa using hS1, hsub0, by omega, m', hix, hm', hlen, hsound, fun k hk => ?_,
        hheld⟩, hdec st1 [] hS1 (by simp; omega)⟩
      rcases hcomp k hk with h | h | ⟨y', hy', hyk⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_append.mp hy' with hy' | hy'
        · exact Or.inr (Or.inr ⟨y', hy', hyk⟩)
        · simp only [List.mem_singleton] at hy'
          subst hy'
          exact (hno k hyk).elim
    cases hy with
    | bool h =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [spec_ok]
      exact hnone fun k hk => by cases hk
    | num h =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [spec_ok]
      exact hnone fun k hk => by cases hk
    | text h =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [spec_ok]
      exact hnone fun k hk => by cases hk
    | ratio h =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [spec_ok]
      exact hnone fun k hk => by cases hk
    | rows h =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [spec_ok]
      exact hnone fun k hk => by cases hk
    | @amount _ r v n fs h hv hq hf =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, Std.bind_assoc]
      have hmm : ∀ q ∈ m ++ m', ∃ κ, PathRep heap q.1.val κ := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hm q hq
        · exact hm' q hq
      refine spec_bind (factor_row_keys_spec hw (alloc.vec.Vec.deref v) (by simpa using hf) hix
        hmm out (by simp; omega) hroom) ?_
      rintro ⟨r, sn1, o1, ⟨⟩⟩ ⟨hr, i1, hi1, hi1le, m'', hix1, hm'', add, ho1, hadd, hfs, hfc⟩
      dsimp only at hr; subst r
      dsimp only at hi1le hix1 hm'' ho1 hadd hfs hfc
      rw [hi1, List.take_length] at hm'' hfs hfc
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
      have hS1 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st1.val
          (St0 ++ []) := by rw [hst1', List.append_nil]; exact hSt0
      -- a row key of a factor is of a path held before or added
      have hcov : ∀ f ∈ fs, ∀ k, RowPre f.1 k → SeenRow heap (m.map (·.1)) k ∨
          ∃ id ∈ out.val ++ add, PathRep heap id.val k := by
        intro f hf' k hk
        rcases hfc f hf' k hk with h | ⟨id, hid, hr⟩
        · rcases seenRow_split h with h | ⟨x', hx', κq, hκq, hr⟩
          · exact Or.inl h
          · rcases hheld x' hx' κq hκq k hr with h | ⟨id, hid, hr⟩
            · exact Or.inl h
            · exact Or.inr ⟨id, List.mem_append_left _ hid, hr⟩
        · exact Or.inr ⟨id, List.mem_append_right _ hid, hr⟩
      refine ⟨⟨St0, by simpa using hS1, hsub0, by omega, m' ++ m'', by simpa using hix1, fun x' hx' => ?_,
        by rw [ho1]; simp; omega, fun id hid => ?_, fun k hk => ?_, fun x' hx' κq hκq k hk => ?_⟩,
        hdec st1 [] hS1 (by simp; omega)⟩
      · rcases List.mem_append.mp hx' with hx' | hx'
        · exact hm' x' hx'
        · obtain ⟨κq, h1, -⟩ := hm'' x' hx'; exact ⟨κq, h1⟩
      · rw [ho1] at hid
        rcases List.mem_append.mp hid with hid | hid
        · exact hsound id hid
        · obtain ⟨k, h1, f, hf', h2⟩ := hfs id hid
          exact ⟨k, h1, hyRV k (rowKey_amount_iff.mpr ⟨f, hf', h2⟩)⟩
      · rw [ho1]
        rcases hcomp k hk with h | ⟨id, hid, hr⟩ | ⟨y', hy', hyk⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨id, List.mem_append_left _ hid, hr⟩)
        · rcases List.mem_append.mp hy' with hy' | hy'
          · exact Or.inr (Or.inr ⟨y', by simpa using hy', hyk⟩)
          · simp only [List.mem_singleton] at hy'
            subst hy'
            obtain ⟨f, hf', hr⟩ := rowKey_amount_iff.mp hyk
            rcases hcov f hf' k hr with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
      · rw [ho1]
        rcases List.mem_append.mp hx' with hx' | hx'
        · rcases hheld x' hx' κq hκq k hk with h | ⟨id, hid, hr⟩
          · exact Or.inl h
          · exact Or.inr ⟨id, List.mem_append_left _ hid, hr⟩
        · obtain ⟨κq', hκq', f, hf', hpre⟩ := hm'' x' hx'
          obtain rfl := given_pathRep_functional hκq hκq'
          exact hcov f hf' k (hk.of_prefix hpre)
    | @range _ a b A B h ha hb =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, Std.bind_assoc]
      refine spec_bind (Machine.room_spec _) ?_
      rintro (u | s) hr
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hr' : st1.val.length ≤ heapRoom := by simpa [alloc.vec.Vec.len] using hr
        simp only [Lemma_irPlanTypingSlot.store, Std.bind_assoc]
        refine spec_bind (alloc.vec.Vec.push_spec st1 b (by omega)) ?_
        intro st2 hst2
        simp only [uncurry, bind_ok]
        simp only [Std.bind_assoc]
        refine spec_bind (alloc.vec.Vec.push_spec st2 a (by rw [hst2]; simp; omega)) ?_
        intro st3 hst3
        simp only [uncurry, bind_ok]
        simp only [spec_ok]
        have hS3 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st3.val
            (St0 ++ [B, A]) := by
          rw [hst3, hst2, hst1']
          simpa using List.rel_append hSt0 (.cons hb (.cons ha .nil))
        refine ⟨⟨St0 ++ [B, A], hS3, fun y' hy' k hk => ?_, by
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, ReqVal.cost] at hcst ⊢; omega, m', hix, hm', hlen, hsound,
          fun k hk => ?_, hheld⟩, hdec st3 [B, A] hS3 (by simp [ReqVal.cost]; omega)⟩
        · rcases List.mem_append.mp hy' with hy' | hy'
          · exact hsub0 y' hy' k hk
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
            rcases hy' with rfl | rfl
            · exact hyRV k (.rangeHi hk)
            · exact hyRV k (.rangeLo hk)
        · rcases hcomp k hk with h | h | ⟨y', hy', hyk⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.mp hy' with hy' | hy'
            · exact Or.inr (Or.inr ⟨y', List.mem_append_left _ hy', hyk⟩)
            · simp only [List.mem_singleton] at hy'
              subst hy'
              rcases rowKey_range_iff.mp hyk with h | h
              · exact Or.inr (Or.inr ⟨A, by simp, h⟩)
              · exact Or.inr (Or.inr ⟨B, by simp, h⟩)
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, RowKeysOut] using (⟨hr.1, by
            have h1 : heapRoom < st1.val.length := by simpa [alloc.vec.Vec.len] using hr.2
            rw [hst1'] at h1; omega⟩ : s = .Index ∧ heapRoom < RV.cost)
    | @list _ v items h hi =>
      rw [vec_index_ok h, bind_ok]
      simp only [eval.query.graph.try_row_value, Std.bind_assoc]
      refine spec_bind (push_items_back_spec st1 (alloc.vec.Vec.deref v)) ?_
      rintro ⟨r1, st2, ⟨⟩⟩ hst2
      simp only [uncurry]
      cases r1 with
      | Ok u =>
        simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        simp only at hst2
        have hS2 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st2.val
            (St0 ++ items.reverse) := by
          rw [hst2, hst1', Proofs.deref_val]
          refine List.rel_append hSt0 ?_
          have : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) v.val items := by
            unfold ids at hi
            exact List.forall₂_map_left_iff.mp hi
          exact List.forall₂_reverse_iff.mpr this
        refine ⟨⟨St0 ++ items.reverse, hS2, fun y' hy' k hk => ?_, by
            simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, ReqVal.cost,
              ← costs_eq] at hcst ⊢; omega, m', hix, hm', hlen, hsound,
          fun k hk => ?_, hheld⟩, hdec st2 items.reverse hS2 ?_⟩
        · rcases List.mem_append.mp hy' with hy' | hy'
          · exact hsub0 y' hy' k hk
          · exact hyRV k (.item (List.mem_reverse.mp hy') hk)
        · rcases hcomp k hk with h | h | ⟨y', hy', hyk⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rcases List.mem_append.mp hy' with hy' | hy'
            · exact Or.inr (Or.inr ⟨y', List.mem_append_left _ hy', hyk⟩)
            · simp only [List.mem_singleton] at hy'
              subst hy'
              obtain ⟨x', hx', h⟩ := rowKey_list_iff.mp hyk
              exact Or.inr (Or.inr ⟨x', List.mem_append_right _ (List.mem_reverse.mpr hx'), h⟩)
        · simp only [ReqVal.cost, List.map_reverse, List.sum_reverse, ← costs_eq]
          omega
      | Err s =>
        simp only at hst2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, RowKeysOut] using (⟨hst2.1, by
            have h1 := hst2.2
            have h2 := hi.length_eq
            have h3 : items.length ≤ (items.map ReqVal.cost).sum := by
              clear * -
              induction items with
              | nil => simp
              | cons y l ih => have := cost_pos y; simp; omega
            simp only [ids, List.length_map] at h2
            rw [hst1', Proofs.deref_val] at h1
            simp only [ReqVal.cost, costs_eq] at hcst
            omega⟩ : s = .Index ∧ heapRoom < RV.cost)

/-- **`row_keys`**: the row keys of the value of `rv`, but those of a path held before, or a stop
for the indices. -/
theorem row_keys_spec (hw : WfHeap nodes heap) (ctx : eval.context.Ctx)
    (hwf : ∀ i v, ctx.request.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i)
    {seen : eval.paths.PathIndex} {m : List (Usize × Usize)} (hs : IxMap seen m)
    (hm : ∀ q ∈ m, ∃ κ, PathRep heap q.1.val κ) {rv : Usize} {RV : ReqVal}
    (hrv : ReqValRep ctx.request.values.val heap rv.val RV)
    (hroom : heap.cells.val.length ≤ heapRoom) :
    eval.query.graph.try_row_keys Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _)
      ctx heap rv seen () ⦃ r => RowKeysOut heap RV m (r.1,r.2.1) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  set vals := ctx.request.values.val with hvals
  unfold eval.query.graph.try_row_keys
  simp only [Lemma_irPlanTypingSlot.store, Std.bind_assoc]
  refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) rv (by simp; omega)) ?_
  intro stk hstk
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.query.graph.try_row_keys_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.paths.PathIndex × Unit × alloc.vec.Vec Usize × alloc.vec.Vec Usize =>
      (q.2.2.2.val.map fun x => szOf vals heap x.val).sum)
    (inv := fun q => RkInv vals heap RV m (q.1,q.2.2.1,q.2.2.2))
  · rintro ⟨sn, ⟨⟩, out, st⟩ inv
    refine spec_mono (row_keys_body hw ctx hwf hm hroom sn out st inv) ?_
    intro result; cases result <;> exact id
  · refine ⟨[RV], by rw [hstk]; simpa using hrv, fun y hy k hk => by simp at hy; subst hy; exact hk,
      by simp, [], by simpa using hs, by simp, by simp, by simp, fun k hk => Or.inr (Or.inr ⟨RV, by simp, hk⟩),
      by simp⟩

end RowKeys

end Lemma.Link.QueryGraph
