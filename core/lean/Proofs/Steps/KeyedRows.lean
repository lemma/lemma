module
public import Proofs.Steps.KeyedBasics
public import Proofs.Steps.GivenCells
public import Proofs.Steps.GivenContext
public import Proofs.Steps.ListsFunBase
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

/-! ### The loops of `parse_rows` -/

theorem kd_key_loop_spec (vs : Slice Usize) (i n : Usize) (key : alloc.vec.Vec Usize) (k : Usize)
    (hk : k.val ≤ n.val) (hb : i.val + 1 + n.val ≤ vs.val.length)
    (hkey : key.val.length + (n.val - k.val) ≤ Usize.max) :
    eval.keyed.parse_rows_loop0_loop0 vs i n key k ⦃ r =>
      r.val = key.val ++ ((vs.val.drop (i.val + 1)).take n.val).drop k.val ⦄ := by
  unfold eval.keyed.parse_rows_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length + (n.val - q.2.val) ≤ Usize.max ∧
      q.1.val ++ ((vs.val.drop (i.val + 1)).take n.val).drop q.2.val =
        key.val ++ ((vs.val.drop (i.val + 1)).take n.val).drop k.val)
  · rintro ⟨c, j⟩ ⟨hj, hcb, hc⟩
    simp only at hj hcb hc ⊢
    unfold eval.keyed.parse_rows_loop0_loop0.body
    split_ifs with hlt
    · have hlt' : j.val < n.val := by simpa using hlt
      have hl := congrArg List.length hc
      simp only [List.length_append, List.length_drop, List.length_take] at hl
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hT : j.val < ((vs.val.drop (i.val + 1)).take n.val).length := by
        simp only [List.length_take, List.length_drop]; omega
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hc']; simp; omega
      rw [hc', hj', ← hc, List.drop_eq_getElem_cons hT]
      have : x = ((vs.val.drop (i.val + 1)).take n.val)[j.val] := by
        rw [hx, List.getElem_take, List.getElem_drop]
        congr 1
        omega
      rw [this]
      simp
    · have hlt' : ¬ j.val < n.val := by simpa using hlt
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le]
      · simp
      · simp only [List.length_take, List.length_drop]; omega
  · exact ⟨hk, hkey, rfl⟩

/-! ### Cells of values and instances -/

theorem kd_rowsRep_snoc {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)} (h : RowsRep nodes cells rows rl)
    {r : eval.heap.Row} {I : Instance} {ks : List Value}
    (hi : InstanceRep nodes cells r.instance.val I)
    (hk : List.Forall₂ (ValueRep nodes cells) (ids r.key) ks) :
    RowsRep nodes cells (rows ++ [r]) (rl ++ [(I, ks)]) := by
  match h with
  | .nil => exact .cons hi hk .nil
  | .cons h1 h2 hr => exact .cons h1 h2 (kd_rowsRep_snoc hr hi hk)

theorem kd_rowsRep_length {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {rows : List eval.heap.Row} {rl : List (Instance × List Value)} (h : RowsRep nodes cells rows rl) :
    rows.length = rl.length := by
  match h with
  | .nil => rfl
  | .cons _ _ hr => simp [kd_rowsRep_length hr]

theorem kd_instance_of_value_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (v : Value) (hv : ValueRep nodes heap.cells.val i.val v) :
    eval.cells.instance_of_value heap i ⦃ r =>
      match v with
      | .inst I => ∃ k, r = some k ∧ InstanceRep nodes heap.cells.val k.val I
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
    (i : Usize) (I : Instance) (hv : ValueRep nodes heap.cells.val i.val (.inst I)) :
    eval.cells.instance_of_value heap i ⦃ r =>
      ∃ k, r = some k ∧ InstanceRep nodes heap.cells.val k.val I ⦄ :=
  kd_instance_of_value_spec heap i (.inst I) hv

theorem kd_instance_of_value_other {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (i : Usize) (v : Value) (hv : ValueRep nodes heap.cells.val i.val v) (h : ∀ I, v ≠ .inst I) :
    eval.cells.instance_of_value heap i ⦃ r => r = none ⦄ := by
  apply spec_mono (kd_instance_of_value_spec heap i v hv)
  intro r hr
  cases v with
  | inst I => exact absurd rfl (h I)
  | _ => exact hr

theorem kd_vec_index {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxe⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, hxe]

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

theorem kd_parse_rows_loop_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs)
    (rows : alloc.vec.Vec eval.heap.Row) (ok1 : Bool) (i : Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep ctx.program.exprs.nodes.val heap.cells.val rows.val rl)
    (hi : i.val ≤ vs.val.length) (hrl : rl.length ≤ i.val)
    (hok : ok1 = true → (KdPR P (xs.drop i.val)).map (rl ++ ·) = KdPR P xs)
    (hnok : ok1 = false → KdPR P xs = none) :
    eval.keyed.parse_rows_loop0 ctx heap vs rows ok1 i ⦃ r =>
      ∃ rl', RowsRep ctx.program.exprs.nodes.val heap.cells.val r.1.val rl' ∧
        (r.2 = true → KdPR P xs = some rl') ∧ (r.2 = false → KdPR P xs = none) ⦄ := by
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.keyed.parse_rows_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Row × Bool × Usize) =>
      if q.2.1 = true then vs.val.length - q.2.2.val + 1 else 0)
    (inv := fun q => q.2.2.val ≤ vs.val.length ∧ ∃ rl, RowsRep ctx.program.exprs.nodes.val heap.cells.val q.1.val rl ∧
      rl.length ≤ q.2.2.val ∧
      (q.2.1 = true → (KdPR P (xs.drop q.2.2.val)).map (rl ++ ·) = KdPR P xs) ∧
      (q.2.1 = false → KdPR P xs = none))
  · rintro ⟨rows, ok1, i⟩ ⟨hi, rl, hrows, hrl, hok, hnok⟩
    simp only at hi hrows hrl hok hnok ⊢
    unfold eval.keyed.parse_rows_loop0.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨rl, hrows, by simp, fun _ => hnok rfl⟩
    | true =>
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : i.val < vs.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        obtain ⟨hl2, hxr⟩ := kd_forall₂_getElem hvs (j := i.val) (by simpa using hlt')
        have hxr' : ValueRep ctx.program.exprs.nodes.val heap.cells.val x.val xs[i.val] := by
          simpa [hx] using hxr
        have hdrop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) :=
          List.drop_eq_getElem_cons hl2
        have hhd := hok rfl
        by_cases hinst : ∃ I, xs[i.val] = .inst I
        · obtain ⟨I, hI⟩ := hinst
          rw [hI] at hxr' hdrop
          step with kd_instance_of_value_inst heap x I hxr' as ⟨o, k, hk, hkI⟩
          subst hk
          obtain ⟨dl, kk, al⟩ := I
          cases hkI with
          | @mk _ dd pp args _ _ _ hcell hd hpath ha =>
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
              refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_⟩, by simp⟩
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
                refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_⟩, by simp⟩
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
                have hmax := Slice.length_ineq vs
                step with kd_key_loop_spec vs i rd.key.len (alloc.vec.Vec.new Usize) 0#usize
                  (by scalar_tac) (by scalar_tac) (by simp [alloc.vec.Vec.new]) as ⟨key, hkey⟩
                have hrl2 : rows.val.length = rl.length := kd_rowsRep_length hrows
                step as ⟨rows1, hrows1⟩
                step as ⟨i7, hi7⟩
                step as ⟨i8, hi8⟩
                have hn : (alloc.vec.Vec.len rd.key).val = D.key.length := hkl2
                have hi8' : i8.val = i.val + 1 + D.key.length := by scalar_tac
                have hkeyv : key.val = (vs.val.drop (i.val + 1)).take D.key.length := by
                  rw [hkey, hn]; simp [alloc.vec.Vec.new]
                have hkids : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val)
                    (ids key) ((xs.drop (i.val + 1)).take D.key.length) := by
                  have := kd_forall₂_take (kd_forall₂_drop hvs (i.val + 1)) D.key.length
                  simpa [ids, hkeyv, List.map_take, List.map_drop] using this
                have hinst : InstanceRep ctx.program.exprs.nodes.val heap.cells.val k.val
                    (.mk dl kk al) := InstanceRep.mk hcell hd hpath ha
                have hrows' := kd_rowsRep_snoc (r := { «instance» := k, key := key }) hrows hinst hkids
                rw [← hrows1] at hrows'
                refine ⟨by omega, ⟨_, hrows', ?_, fun _ => ?_, by simp⟩, ?_⟩
                · rw [List.length_append]; simp; omega
                · rw [hdrop, kd_pr_inst, kd_keyLen_mk, hPD] at hhd
                  simp only [Option.map_some, Option.bind_some] at hhd
                  have hnl : ¬ (xs.drop (i.val + 1)).length < D.key.length := by omega
                  simp only [hnl, ↓reduceIte, Option.map_map] at hhd
                  rw [hi8', ← hhd, List.drop_drop]
                  congr 1
                  funext r
                  simp
                · simp only [↓reduceIte]
                  omega
        · have hni : ∀ I, xs[i.val] ≠ .inst I := fun I h => hinst ⟨I, h⟩
          step with kd_instance_of_value_other heap x _ hxr' hni as ⟨o, ho⟩
          subst ho
          simp only [spec_ok]
          refine ⟨hi, ⟨rl, hrows, hrl, by simp, fun _ => ?_⟩, by simp⟩
          rw [hdrop, kd_pr_not_inst P _ _ hni] at hhd
          simpa using hhd.symm
      · have hlt' : ¬ i.val < vs.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have hil : i.val = vs.val.length := by omega
        have h0 : xs.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        have := hok rfl
        rw [h0, kd_pr_nil] at this
        refine ⟨rl, hrows, fun _ => ?_, by simp⟩
        simpa using this.symm
  · exact ⟨hi, rl, hrows, hrl, hok, hnok⟩

theorem kd_parse_rows_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    eval.keyed.parse_rows ctx heap vs ⦃ r =>
      match r, P.parseRows xs.length xs with
      | none, none => True
      | some rows, some rows' => RowsRep ctx.program.exprs.nodes.val heap.cells.val rows.val rows'
      | _, _ => False ⦄ := by
  unfold eval.keyed.parse_rows
  have hloop := kd_parse_rows_loop_spec ctx heap P hp vs xs hvs (alloc.vec.Vec.new eval.heap.Row)
    true 0#usize [] (by simp [alloc.vec.Vec.new]; exact .nil) (by simp) (by simp)
    (by simp [KdPR]) (by simp)
  refine spec_bind hloop ?_
  rintro ⟨rows, ok1⟩ ⟨rl, hr, h1, h2⟩
  cases ok1 with
  | true =>
    show spec (if true = true then ok (some rows) else ok none) _
    simp only [↓reduceIte, spec_ok]
    have this : P.parseRows xs.length xs = some rl := h1 rfl
    rw [this]
    exact hr
  | false =>
    show spec (if false = true then ok (some rows) else ok none) _
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have this : P.parseRows xs.length xs = none := h2 rfl
    rw [this]
    trivial

end Lemma.Proofs

namespace Lemma.Link

open Lemma.Proofs

theorem parseRows_proof : Pure.parseRows := by
  intro ctx heap c vs xs hP hvs
  exact spec_imp_exists (kd_parse_rows_spec ctx heap c.prog hP.1 vs xs hvs)

end Lemma.Link
