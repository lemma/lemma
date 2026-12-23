module
public import Proofs.Steps.KeyedBasics
public import Proofs.Steps.GivenCells
public import Proofs.Steps.GivenContext
public import Specification.Link.Steps
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineFun
public import Proofs.Steps.KeyedParts

/-! `Program.parseRows` does not depend on its fuel once the fuel is the length of the list, and
unfolds by the head of the list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-- The rows of a flat list of values, with the fuel its length gives. -/
def KdPR (P : Program) (xs : List Value) : Option (List (Instance × List Value)) :=
  P.parseRows xs.length xs

theorem kd_parseRows_fuel (P : Program) :
    ∀ (f g : Nat) (xs : List Value), xs.length ≤ f → xs.length ≤ g →
      P.parseRows f xs = P.parseRows g xs := by
  intro f
  induction f with
  | zero =>
    intro g xs hf hg
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases g <;> simp [Program.parseRows]
  | succ f ih =>
    intro g xs hf hg
    cases g with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp [Program.parseRows]
    | succ g =>
      cases xs with
      | nil => simp [Program.parseRows]
      | cons x vs =>
        cases x with
        | inst j =>
          simp only [Program.parseRows]
          congr 1
          funext n
          split_ifs with h
          · rfl
          · have h1 : (vs.drop n).length ≤ f := by
              simp only [List.length_cons] at hf; simp only [List.length_drop]; omega
            have h2 : (vs.drop n).length ≤ g := by
              simp only [List.length_cons] at hg; simp only [List.length_drop]; omega
            rw [ih g (vs.drop n) h1 h2]
        | _ => simp [Program.parseRows]

theorem kd_pr_nil (P : Program) : KdPR P [] = some [] := by
  simp [KdPR, Program.parseRows]

theorem kd_pr_not_inst (P : Program) (x : Value) (vs : List Value) (h : ∀ j, x ≠ .inst j) :
    KdPR P (x :: vs) = none := by
  cases x with
  | inst j => exact absurd rfl (h j)
  | _ => simp [KdPR, Program.parseRows]

theorem kd_keyLen_mk (P : Program) (dl : Nat) (k : Key) (al : List (Nat × Thunk)) :
    P.keyLen (Instance.mk dl k al).definition = (P.definitions[dl]?).map (·.key.length) := rfl

theorem kd_pr_inst (P : Program) (j : Instance) (vs : List Value) :
    KdPR P (.inst j :: vs) = (P.keyLen j.definition).bind fun n =>
      if vs.length < n then none
      else (KdPR P (vs.drop n)).map fun rest => (j, vs.take n) :: rest := by
  simp only [KdPR, List.length_cons, Program.parseRows]
  congr 1
  funext n
  split_ifs with h
  · rfl
  · rw [kd_parseRows_fuel P vs.length (vs.drop n).length (vs.drop n) (by simp) le_rfl]

/-- The rows that a flat list gives hold all its values: an instance and its key each. -/
theorem kd_pr_length (P : Program) :
    ∀ (n : Nat) (xs : List Value) (rl : List (Instance × List Value)), xs.length ≤ n →
      KdPR P xs = some rl → (rl.map fun r => r.2.length + 1).sum = xs.length := by
  intro n
  induction n with
  | zero =>
    intro xs rl hn h
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [kd_pr_nil] at h
    cases h
    rfl
  | succ n ih =>
    intro xs rl hn h
    cases xs with
    | nil =>
      rw [kd_pr_nil] at h
      cases h
      rfl
    | cons x vs =>
      by_cases hx : ∃ j, x = .inst j
      · obtain ⟨j, rfl⟩ := hx
        rw [kd_pr_inst] at h
        cases hk : P.keyLen j.definition with
        | none => rw [hk] at h; simp at h
        | some k =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          by_cases hlt : vs.length < k
          · simp [hlt] at h
          · simp only [hlt, ↓reduceIte] at h
            cases hrest : KdPR P (vs.drop k) with
            | none => rw [hrest] at h; simp at h
            | some rest =>
              rw [hrest] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              have := ih (vs.drop k) rest (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega) hrest
              simp only [List.map_cons, List.sum_cons, List.length_take, List.length_cons, List.length_drop] at this ⊢
              omega
      · have hni : ∀ j, x ≠ .inst j := fun j h => hx ⟨j, h⟩
        rw [kd_pr_not_inst P x vs hni] at h
        simp at h

/-! ### Cells of values and instances -/

theorem kd_rowsRep_snoc {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Nat}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes heap vs rows rl)
    {r : eval.heap.Row} {I : Instance} {ks : List Value}
    (hi : InstanceRep nodes heap r.instance.val I)
    (hs : r.key_start.val + r.key_len.val ≤ vs.length)
    (hk : List.Forall₂ (ValueRep nodes heap) ((vs.drop r.key_start.val).take r.key_len.val) ks) :
    RowsRep nodes heap vs (rows ++ [r]) (rl ++ [(I, ks)]) := by
  match h with
  | .nil => exact .cons hi hs hk .nil
  | .cons h1 h2 h3 hr => exact .cons h1 h2 h3 (kd_rowsRep_snoc hr hi hs hk)

theorem kd_rowsRep_length {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Nat}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes heap vs rows rl) :
    rows.length = rl.length := by
  match h with
  | .nil => rfl
  | .cons _ _ _ hr => simp [kd_rowsRep_length hr]

/-- `key_of`: the ids of the key of a row, among the values of the table. -/
theorem kd_key_of_spec (vs : Slice Usize) (row : eval.heap.Row)
    (h : row.key_start.val + row.key_len.val ≤ vs.val.length) :
    eval.keyed.key_of vs row ⦃ r =>
      r.val.map (·.val) = ((vs.val.map (·.val)).drop row.key_start.val).take row.key_len.val ⦄ := by
  unfold eval.keyed.key_of
  have hmax := vs.property
  step as ⟨e, he⟩
  step as ⟨s1, hs1, _⟩
  rw [hs1, List.slice, he, List.map_take, List.map_drop]
  congr 2
  omega

theorem kd_instance_of_value_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (v : Value) (hv : ValueRep nodes heap i.val v) :
    eval.cells.instance_of_value heap i ⦃ r =>
      match v with
      | .inst I => ∃ k, r = some k ∧ InstanceRep nodes heap k.val I
      | _ => r = none ⦄ := by
  unfold eval.cells.instance_of_value
  cases hv with
  | inst h hj =>
    rw [kd_index_cell _ _ h]
    simp
    exact hj
  | bool h => rw [kd_index_cell _ _ h]; simp
  | num h _ _ => rw [kd_index_cell _ _ h]; simp
  | amt h _ _ _ => rw [kd_index_cell _ _ h]; simp
  | text h _ => rw [kd_index_cell _ _ h]; simp
  | range h _ _ => rw [kd_index_cell _ _ h]; simp
  | list h _ => rw [kd_index_cell _ _ h]; simp
  | keyed h _ => rw [kd_index_cell _ _ h]; simp

theorem kd_instance_of_value_inst {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (I : Instance) (hv : ValueRep nodes heap i.val (.inst I)) :
    eval.cells.instance_of_value heap i ⦃ r =>
      ∃ k, r = some k ∧ InstanceRep nodes heap k.val I ⦄ :=
  kd_instance_of_value_spec heap i (.inst I) hv

/-- `instance_of_value` of an instance value: the instance that its cell holds. -/
theorem kd_instance_of_value_cell {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (I : Instance) (hv : ValueRep nodes heap i.val (.inst I)) :
    eval.cells.instance_of_value heap i ⦃ r =>
      ∃ k, r = some k ∧ InstanceRep nodes heap k.val I ∧
        heap.cells.val[i.val]? = some (.Inst k) ⦄ := by
  unfold eval.cells.instance_of_value
  cases hv with
  | inst h hj =>
    rw [kd_index_cell _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨_, rfl, hj, h⟩

theorem kd_instance_of_value_other {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (v : Value) (hv : ValueRep nodes heap i.val v) (h : ∀ I, v ≠ .inst I) :
    eval.cells.instance_of_value heap i ⦃ r => r = none ⦄ := by
  apply spec_mono (kd_instance_of_value_spec heap i v hv)
  intro r hr
  cases v with
  | inst I => exact absurd rfl (h I)
  | _ => exact hr

theorem kd_definition_spec (ctx : eval.context.Ctx) (P : Program) (d : Usize)
    (hp : ProgramRep ctx.program P) :
    eval.context.Ctx.definition ctx d ⦃ r =>
      match P.definitions[d.val]? with
      | none => r = none
      | some D => ∃ rd, r = some rd ∧ rd.key.val.length = D.key.length ∧
          ∃ hl : d.val < ctx.program.definitions.val.length,
            ctx.program.definitions.val[d.val] = rd ⦄ := by
  unfold eval.context.Ctx.definition
  have h1 := given_forall₂_getElem? hp.1 d.val
  dsimp only
  split_ifs with hlt
  · have hd : d.val < ctx.program.definitions.val.length := by
      have : d.val < (alloc.vec.Vec.len ctx.program.definitions).val := hlt
      simpa [alloc.vec.Vec.len_val] using this
    step as ⟨d1, hd1⟩
    rw [List.getElem?_eq_getElem hd] at h1
    cases hP : P.definitions[d.val]? with
    | none => rw [hP] at h1; exact h1.elim
    | some D =>
      rw [hP] at h1
      exact ⟨d1, by rw [hd1], by rw [hd1]; exact h1.2.1.length_eq, hd, hd1.symm⟩
  · have hd : ¬ d.val < ctx.program.definitions.val.length := by
      intro hd
      apply hlt
      show d.val < (alloc.vec.Vec.len ctx.program.definitions).val
      simpa [alloc.vec.Vec.len_val] using hd
    simp only [spec_ok]
    rw [List.getElem?_eq_none (by omega)] at h1
    cases hP : P.definitions[d.val]? with
    | none => simp
    | some D => rw [hP] at h1; exact h1.elim

/-! ### `parse_rows` -/

theorem kd_forall₂_drop {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : Nat) : List.Forall₂ R (l₁.drop n) (l₂.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simpa using List.Forall₂.cons hr ‹_›
    | succ n => simpa using ih n

theorem kd_forall₂_take {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (n : Nat) : List.Forall₂ R (l₁.take n) (l₂.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => simpa using List.Forall₂.cons hr (ih n)

/-- A row laid out after the rows `rs`: its instance value, then its key. -/
theorem kd_layout_snoc (heap : eval.heap.Heap) (r : eval.heap.Row) (v : Nat) (K : List Nat)
    (hc : heap.cells.val[v]? = some (.Inst r.instance)) (hl : r.key_len.val = K.length) :
    ∀ (rs : List eval.heap.Row) (o : Nat) (A : List Nat), KeyedLayout heap o rs A →
      r.key_start.val = o + A.length + 1 →
      KeyedLayout heap o (rs ++ [r]) (A ++ v :: K) := by
  intro rs
  induction rs with
  | nil =>
    intro o A h hs
    simp only [KeyedLayout] at h
    subst h
    simp only [List.nil_append, KeyedLayout, List.length_nil] at hs ⊢
    refine ⟨hc, by omega, by omega, ?_⟩
    rw [hl, List.drop_length]
  | cons r0 rs ih =>
    intro o A h hs
    cases A with
    | nil => simp [KeyedLayout] at h
    | cons a A =>
      simp only [KeyedLayout] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [List.cons_append, KeyedLayout, List.length_append, List.length_cons]
      refine ⟨h1, h2, by omega, ?_⟩
      rw [List.drop_append_of_le_length h3]
      exact ih _ _ h4 (by simp only [List.length_cons, List.length_drop] at hs ⊢; omega)

theorem kd_take_split (L : List Nat) (i n : Nat) (h : i < L.length) :
    L.take (i + 1 + n) = L.take i ++ L[i] :: (L.drop (i + 1)).take n := by
  rw [List.take_add, List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.append_assoc, List.singleton_append]

abbrev directRows := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.heap.Row

theorem kd_parse_rows_loop_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (rows : alloc.vec.Vec eval.heap.Row) (ok1 : Bool) (i : Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rl)
    (hi : i.val ≤ vs.val.length) (hrl : rl.length ≤ i.val)
    (hok : ok1 = true → (KdPR P (xs.drop i.val)).map (rl ++ ·) = KdPR P xs)
    (hnok : ok1 = false → KdPR P xs = none)
    (hlay : ok1 = true → KeyedLayout heap 0 rows.val ((vs.val.map (·.val)).take i.val)) :
    eval.keyed.try_parse_rows_loop directRows ctx.program ctx.annotations ctx.tables
      ctx.request heap vs () rows ok1 i ⦃ r =>
      ∃ result, r = (.Ok result,()) ∧
      match result, P.parseRows xs.length xs with
      | none, none => True
      | some rows, some rows' => RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rows' ∧
        KeyedLayout heap 0 rows.val (vs.val.map (·.val))
      | _, _ => False ⦄ := by
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.keyed.try_parse_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × alloc.vec.Vec eval.heap.Row × Bool × Usize) =>
      if q.2.2.1 = true then vs.val.length - q.2.2.2.val + 1 else 0)
    (inv := fun q => q.2.2.2.val ≤ vs.val.length ∧ ∃ rl, RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) q.2.1.val rl ∧
      rl.length ≤ q.2.2.2.val ∧
      (q.2.2.1 = true → (KdPR P (xs.drop q.2.2.2.val)).map (rl ++ ·) = KdPR P xs) ∧
      (q.2.2.1 = false → KdPR P xs = none) ∧
      (q.2.2.1 = true → KeyedLayout heap 0 q.2.1.val ((vs.val.map (·.val)).take q.2.2.2.val)))
  · rintro ⟨⟨⟩,rows, ok1, i⟩ ⟨hi, rl, hrows, hrl, hok, hnok, hlay⟩
    simp only at hi hrows hrl hok hnok hlay ⊢
    unfold eval.keyed.try_parse_rows_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have eq : P.parseRows xs.length xs = none := hnok rfl
      refine ⟨_,rfl,?_⟩
      rw [eq]
      trivial
    | true =>
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : i.val < vs.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        obtain ⟨hl2, hxr⟩ := kd_forall₂_getElem hvs (j := i.val) (by simpa using hlt')
        have hxr' : ValueRep ctx.program.exprs.nodes.val heap x.val xs[i.val] := by
          simpa [hx] using hxr
        have hdrop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) :=
          List.drop_eq_getElem_cons hl2
        have hhd := hok rfl
        by_cases hinst : ∃ I, xs[i.val] = .inst I
        · obtain ⟨I, hI⟩ := hinst
          rw [hI] at hxr' hdrop
          step with kd_instance_of_value_cell heap x I hxr' as ⟨o, k, hk, hkI, hxc⟩
          subst hk
          obtain ⟨dl, kk, al⟩ := I
          have hkI0 := hkI
          cases hkI with
          | @mk _ dd pp args _ _ _ hcell hd hpath hsp ha =>
            have h3 : eval.cells.instance_definition heap k ⦃ r => r = dd ⦄ := by
              rw [given_instance_definition heap k dd pp args hcell]
              exact (spec_ok _).mpr rfl
            step with h3 as ⟨d', hd'⟩
            subst hd'
            step with kd_definition_spec ctx P d' hp as ⟨o1, ho1⟩
            have hdl : d'.val = dl := hd.1
            rw [hdl] at ho1
            have hlen2 : (xs.drop (i.val + 1)).length = vs.val.length - (i.val + 1) := by
              simp [hlen]
            cases hPD : P.definitions[dl]? with
            | none =>
              rw [hPD] at ho1
              subst ho1
              simp only [spec_ok]
              refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_, by simp⟩, by simp⟩
              have hnone : KdPR P (.inst (.mk dl kk al) :: xs.drop (i.val + 1)) = none := by
                rw [kd_pr_inst, kd_keyLen_mk, hPD]
                rfl
              rw [hdrop, hnone] at hhd
              simpa using hhd.symm
            | some D =>
              rw [hPD] at ho1
              obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
              subst hrd
              have hkl2 : (alloc.vec.Vec.len rd.key).val = D.key.length := by
                simp [hkl]
              have hvl : (Slice.len vs).val = vs.val.length := Slice.len_val vs
              step as ⟨i5, hi5⟩
              step as ⟨i6, hi6⟩
              split_ifs with hlt6
              · simp only [spec_ok]
                refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_, by simp⟩, by simp⟩
                have hlt6' : (xs.drop (i.val + 1)).length < D.key.length := by
                  have h1 : i6.val < (alloc.vec.Vec.len rd.key).val := by scalar_tac
                  omega
                have hnone : KdPR P (.inst (.mk dl kk al) :: xs.drop (i.val + 1)) = none := by
                  rw [kd_pr_inst, kd_keyLen_mk, hPD]
                  simp only [Option.map_some, Option.bind_some, hlt6', ↓reduceIte]
                rw [hdrop, hnone] at hhd
                simpa using hhd.symm
              · have hge : D.key.length ≤ xs.length - (i.val + 1) := by
                  have h1 : ¬ i6.val < (alloc.vec.Vec.len rd.key).val := by scalar_tac
                  omega
                have hrl2 : rows.val.length = rl.length := kd_rowsRep_length hrows
                obtain ⟨rows1,push,hrows1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec rows
                  ({ «instance» := k, key_start := i5, key_len := alloc.vec.Vec.len rd.key } :
                    eval.heap.Row) (by scalar_tac))
                simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push,
                  bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
                step as ⟨i7, hi7⟩
                step as ⟨i8, hi8⟩
                have hn : (alloc.vec.Vec.len rd.key).val = D.key.length := hkl2
                have hi8' : i8.val = i.val + 1 + D.key.length := by scalar_tac
                have hkids : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap)
                    (((vs.val.map (·.val)).drop i5.val).take (alloc.vec.Vec.len rd.key).val)
                    ((xs.drop (i.val + 1)).take D.key.length) := by
                  have := kd_forall₂_take (kd_forall₂_drop hvs (i.val + 1)) D.key.length
                  rw [hn, hi5]
                  exact this
                have hks : i5.val + (alloc.vec.Vec.len rd.key).val ≤ (vs.val.map (·.val)).length := by
                  simp only [List.length_map]; omega
                have hinst : InstanceRep ctx.program.exprs.nodes.val heap k.val
                    (.mk dl kk al) := hkI0
                have hrows' := kd_rowsRep_snoc
                  (r := { «instance» := k, key_start := i5, key_len := alloc.vec.Vec.len rd.key })
                  hrows hinst hks hkids
                rw [← hrows1] at hrows'
                refine ⟨by omega, ⟨_, hrows', ?_, fun _ => ?_, by simp, fun _ => ?_⟩, ?_⟩
                · rw [List.length_append]; simp; omega
                · rw [hdrop, kd_pr_inst, kd_keyLen_mk, hPD] at hhd
                  simp only [Option.map_some, Option.bind_some] at hhd
                  have hnl : ¬ (xs.drop (i.val + 1)).length < D.key.length := by omega
                  simp only [hnl, ↓reduceIte, Option.map_map] at hhd
                  rw [hi8', ← hhd, List.drop_drop]
                  congr 1
                  funext r
                  simp
                · rw [hrows1, hi8', ← hn,
                    kd_take_split _ _ _ (by simp only [List.length_map]; exact hlt')]
                  refine kd_layout_snoc heap _ _ _ (by simpa [hx] using hxc)
                    (by have h1 : rd.key.val.length = D.key.length := by simpa using hn
                        simp; omega) _ _ _
                    (hlay rfl) ?_
                  simp only [List.length_take, List.length_map, hi5]
                  omega
                · simp only [↓reduceIte]
                  omega
        · have hni : ∀ I, xs[i.val] ≠ .inst I := fun I h => hinst ⟨I, h⟩
          step with kd_instance_of_value_other heap x _ hxr' hni as ⟨o, ho⟩
          subst ho
          simp only [spec_ok]
          refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_, by simp⟩, by simp⟩
          rw [hdrop, kd_pr_not_inst P _ _ hni] at hhd
          simpa using hhd.symm
      · have hlt' : ¬ i.val < vs.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have hil : i.val = vs.val.length := by omega
        have h0 : xs.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        have := hok rfl
        rw [h0, kd_pr_nil] at this
        have eq : P.parseRows xs.length xs = some rl := by simpa [KdPR] using this.symm
        refine ⟨_,rfl,?_⟩
        rw [eq]
        have h1 := hlay rfl
        rw [hil, ← List.length_map (f := fun x : Usize => x.val), List.take_length] at h1
        exact ⟨hrows,h1⟩
  · exact ⟨hi, rl, hrows, hrl, hok, hnok, hlay⟩

theorem kd_parse_rows_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    ∃ r, eval.keyed.try_parse_rows directRows ctx heap vs () = ok (.Ok r,()) ∧
      match r, P.parseRows xs.length xs with
      | none, none => True
      | some rows, some rows' => RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rows' ∧
        KeyedLayout heap 0 rows.val (vs.val.map (·.val))
      | _, _ => False := by
  have hloop := kd_parse_rows_loop_spec ctx heap P hp vs xs hvs (alloc.vec.Vec.new eval.heap.Row)
    true 0#usize [] (by simp [alloc.vec.Vec.new]; exact .nil) (by simp) (by simp)
    (by simp [KdPR]) (by simp) (by simp [KeyedLayout, alloc.vec.Vec.new])
  obtain ⟨_,run,result,rfl,post⟩ := spec_imp_exists hloop
  exact ⟨result,run,post⟩

end Lemma.Proofs
