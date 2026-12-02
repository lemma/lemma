module
public import Specification.Link.Functions
public import Proofs.Math.Vectors

/-! The parts of a node outside the bodies of list operators (`parts_outside_bodies` of
`core/src/eval/context.rs`), against the Lean `Expr.parts` and `Expr.bodyOp?`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- A loop that pushes the ids of every item of a list, in order. -/
theorem push_loop_generic {α : Type}
    (items : alloc.vec.Vec α) (f : α → List Usize)
    (body : alloc.vec.Vec Usize → Usize → Result (ControlFlow (alloc.vec.Vec Usize × Usize)
      (alloc.vec.Vec Usize)))
    (hstep : ∀ (parts : alloc.vec.Vec Usize) (i : Usize) (x : α), items.val[i.val]? = some x →
      parts.val.length + (f x).length ≤ Usize.max →
      body parts i ⦃ r => ∃ (parts' : alloc.vec.Vec Usize) (i' : Usize),
        r = cont (parts', i') ∧ parts'.val = parts.val ++ f x ∧ i'.val = i.val + 1 ⦄)
    (hdone : ∀ (parts : alloc.vec.Vec Usize) (i : Usize), items.val.length ≤ i.val →
      body parts i = ok (done parts))
    (out : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ items.val.length)
    (hlen : out.val.length + ((items.val.drop i.val).flatMap f).length ≤ Usize.max) :
    loop (fun (q : alloc.vec.Vec Usize × Usize) => body q.1 q.2) (out, i) ⦃ r =>
      r.val = out.val ++ (items.val.drop i.val).flatMap f ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ items.val.length ∧
      q.1.val.length + ((items.val.drop q.2.val).flatMap f).length ≤ Usize.max ∧
      out.val ++ (items.val.drop i.val).flatMap f =
        q.1.val ++ (items.val.drop q.2.val).flatMap f)
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    by_cases hc : j.val < items.val.length
    · have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hc
      have hd : (items.val.drop j.val) = items.val[j.val] :: items.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hc
      rw [hd, List.flatMap_cons] at hl he
      simp only [List.length_append] at hl
      have hb := hstep o j _ hx (by omega)
      refine spec_mono hb ?_
      rintro r ⟨o', j', rfl, ho, hj'⟩
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [ho, hj', List.length_append]; omega
      · rw [he, ho, hj', List.append_assoc]
    · rw [hdone o j (by omega)]
      simp only [spec_ok]
      rw [he, List.drop_of_length_le (by omega)]
      simp
  · exact ⟨hi, hlen, rfl⟩

/-- The body of the loops that push the ids of a `Vec` of ids. -/
def idsBody (es : alloc.vec.Vec Usize) (parts : alloc.vec.Vec Usize) (i : Usize) :
    Result (ControlFlow (alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize)) := do
  let i1 := alloc.vec.Vec.len es
  if i < i1
  then
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) es i
    let parts1 ← alloc.vec.Vec.push parts i2
    let i3 ← i + 1#usize
    ok (cont (parts1, i3))
  else ok (done parts)

theorem ids_loop_spec (es : alloc.vec.Vec Usize) (out : alloc.vec.Vec Usize)
    (hlen : out.val.length + es.val.length ≤ Usize.max) :
    loop (fun (q : alloc.vec.Vec Usize × Usize) => idsBody es q.1 q.2) (out, 0#usize) ⦃ r =>
      r.val = out.val ++ es.val ⦄ := by
  have h := push_loop_generic es (fun x => [x]) (idsBody es) ?_ ?_ out 0#usize (by simp)
    (by simpa using hlen)
  · simpa using h
  · intro parts i x hx hl
    have hi : i.val < es.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hc : i < alloc.vec.Vec.len es := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold idsBody
    simp only [hc, ↓reduceIte]
    step as ⟨a, ha⟩
    step as ⟨p1, hp1⟩
    step as ⟨i3, hi3⟩
    refine ⟨p1, i3, rfl, ?_, hi3⟩
    rw [hp1]
    congr
    have := List.getElem?_eq_getElem hi
    simp_all
  · intro parts i hi
    have hc : ¬ i < alloc.vec.Vec.len es := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold idsBody
    simp only [hc, ↓reduceIte]

/-- The ids that a node has outside the bodies of list operators: the operand of a list operator
with a body, and the parts of any other node. -/
def partsOut : ir.program.Node → List Nat
  | .Given _ (some j) => [j.val]
  | .Project e _ _ _ => [e.val]
  | .Apply _ _ args => args.val.map (·.expr.val)
  | .Unit fs => fs.val.map (·.instance.val)
  | .Prim _ es => ids es
  | .Range a b => [a.val, b.val]
  | .Lower e => [e.val]
  | .Upper e => [e.val]
  | .Member a b => [a.val, b.val]
  | .And es => ids es
  | .Or es => ids es
  | .Choose d bs _ => d.val :: bs.val.flatMap fun b => [b.condition.val, b.value.val]
  | .Violate _ es _ => ids es
  | .List es _ => ids es
  | .Append a b => [a.val, b.val]
  | .Map l _ => [l.val]
  | .Filter l _ => [l.val]
  | .Sort l _ _ => [l.val]
  | .Find l _ => [l.val]
  | .Any l _ => [l.val]
  | .All l _ => [l.val]
  | .Sum l _ _ => [l.val]
  | .Product l _ => [l.val]
  | .Top a b => [a.val, b.val]
  | .First e => [e.val]
  | .Last e => [e.val]
  | .Unique e => [e.val]
  | .Index e => [e.val]
  | .Lookup t ks => t.val :: ids ks
  | _ => []

theorem new_val : (alloc.vec.Vec.new Usize).val = [] := by simp [alloc.vec.Vec.new]

theorem apply_loop_spec (args : alloc.vec.Vec ir.program.Argument)
    (h : args.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop0 args (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      ids r = args.val.map (·.expr.val) ⦄ := by
  unfold eval.context.parts_outside_bodies_loop0
  have := push_loop_generic args (fun a => [a.expr])
    (eval.context.parts_outside_bodies_loop0.body args) ?_ ?_ (alloc.vec.Vec.new Usize) 0#usize
    (by simp) (by simp [List.length_flatMap])
  · refine spec_mono this ?_
    intro r hr
    simp only [ids, hr, new_val, List.nil_append]
    induction args.val <;> simp_all
  · intro parts i x hx hl
    have hi : i.val < args.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hc : i < alloc.vec.Vec.len args := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop0.body
    simp only [hc, ↓reduceIte]
    step as ⟨a, ha⟩
    step as ⟨p1, hp1⟩
    step as ⟨i3, hi3⟩
    refine ⟨p1, i3, rfl, ?_, hi3⟩
    rw [hp1]
    have := List.getElem?_eq_getElem hi
    simp_all
  · intro parts i hi
    have hc : ¬ i < alloc.vec.Vec.len args := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop0.body
    simp only [hc, ↓reduceIte]

theorem factors_loop_spec (fs : alloc.vec.Vec ir.program.Factor)
    (h : fs.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop1 fs (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      ids r = fs.val.map (·.instance.val) ⦄ := by
  unfold eval.context.parts_outside_bodies_loop1
  have := push_loop_generic fs (fun a => [a.instance])
    (eval.context.parts_outside_bodies_loop1.body fs) ?_ ?_ (alloc.vec.Vec.new Usize) 0#usize
    (by simp) (by simp [List.length_flatMap])
  · refine spec_mono this ?_
    intro r hr
    simp only [ids, hr, new_val, List.nil_append]
    induction fs.val <;> simp_all
  · intro parts i x hx hl
    have hi : i.val < fs.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hc : i < alloc.vec.Vec.len fs := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop1.body
    simp only [hc, ↓reduceIte]
    step as ⟨a, ha⟩
    step as ⟨p1, hp1⟩
    step as ⟨i3, hi3⟩
    refine ⟨p1, i3, rfl, ?_, hi3⟩
    rw [hp1]
    have := List.getElem?_eq_getElem hi
    simp_all
  · intro parts i hi
    have hc : ¬ i < alloc.vec.Vec.len fs := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop1.body
    simp only [hc, ↓reduceIte]

theorem branches_loop_spec (bs : alloc.vec.Vec ir.program.Branch) (out : alloc.vec.Vec Usize)
    (h : out.val.length + 2 * bs.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop5 bs out 0#usize ⦃ r =>
      r.val = out.val ++ bs.val.flatMap (fun b => [b.condition, b.value]) ⦄ := by
  unfold eval.context.parts_outside_bodies_loop5
  have := push_loop_generic bs (fun b => [b.condition, b.value])
    (eval.context.parts_outside_bodies_loop5.body bs) ?_ ?_ out 0#usize
    (by simp) (by
      have h0 : (0#usize).val = 0 := by simp
      rw [h0, List.drop_zero, List.length_flatMap]
      have : (bs.val.map fun b => ([b.condition, b.value] : List Usize).length).sum
          = 2 * bs.val.length := by
        induction bs.val with
        | nil => simp
        | cons x xs ih => simp at ih ⊢; omega
      omega)
  · simpa using this
  · intro parts i x hx hl
    have hi : i.val < bs.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hc : i < alloc.vec.Vec.len bs := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop5.body
    simp only [hc, ↓reduceIte]
    simp only [List.length_cons, List.length_nil] at hl
    step as ⟨a, ha⟩
    step as ⟨p1, hp1⟩
    have hl1 : p1.val.length < Usize.max := by rw [hp1]; simp; scalar_tac
    step as ⟨p2, hp2⟩
    step as ⟨i3, hi3⟩
    refine ⟨p2, i3, rfl, ?_, hi3⟩
    rw [hp2, hp1]
    have := List.getElem?_eq_getElem hi
    simp_all
  · intro parts i hi
    have hc : ¬ i < alloc.vec.Vec.len bs := by simp [alloc.vec.Vec.len]; scalar_tac
    unfold eval.context.parts_outside_bodies_loop5.body
    simp only [hc, ↓reduceIte]

theorem loop2_spec (es : alloc.vec.Vec Usize) (h : es.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop2 es (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = es.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop2
  have e : eval.context.parts_outside_bodies_loop2.body es = idsBody es := rfl
  rw [e]
  have := ids_loop_spec es (alloc.vec.Vec.new Usize) (by simp [h])
  simpa [new_val] using this

theorem loop3_spec (es : alloc.vec.Vec Usize) (h : es.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop3 es (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = es.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop3
  have e : eval.context.parts_outside_bodies_loop3.body es = idsBody es := rfl
  rw [e]
  have := ids_loop_spec es (alloc.vec.Vec.new Usize) (by simp [h])
  simpa [new_val] using this

theorem loop4_spec (es : alloc.vec.Vec Usize) (h : es.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop4 es (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = es.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop4
  have e : eval.context.parts_outside_bodies_loop4.body es = idsBody es := rfl
  rw [e]
  have := ids_loop_spec es (alloc.vec.Vec.new Usize) (by simp [h])
  simpa [new_val] using this

theorem loop6_spec (es : alloc.vec.Vec Usize) (h : es.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop6 es (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = es.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop6
  have e : eval.context.parts_outside_bodies_loop6.body es = idsBody es := rfl
  rw [e]
  have := ids_loop_spec es (alloc.vec.Vec.new Usize) (by simp [h])
  simpa [new_val] using this

theorem loop7_spec (es : alloc.vec.Vec Usize) (h : es.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop7 es (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = es.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop7
  have e : eval.context.parts_outside_bodies_loop7.body es = idsBody es := rfl
  rw [e]
  have := ids_loop_spec es (alloc.vec.Vec.new Usize) (by simp [h])
  simpa [new_val] using this

theorem loop8_spec (ks : alloc.vec.Vec Usize) (out : alloc.vec.Vec Usize)
    (h : out.val.length + ks.val.length ≤ Usize.max) :
    eval.context.parts_outside_bodies_loop8 ks out 0#usize ⦃ r =>
      r.val = out.val ++ ks.val ⦄ := by
  unfold eval.context.parts_outside_bodies_loop8
  have e : eval.context.parts_outside_bodies_loop8.body ks = idsBody ks := rfl
  rw [e]
  exact ids_loop_spec ks out h

theorem push_new (a : Usize) :
    alloc.vec.Vec.push (alloc.vec.Vec.new Usize) a ⦃ r => ids r = [a.val] ⦄ := by
  step as ⟨r, hr⟩
  simp [ids, hr]

theorem push_new_val (a : Usize) :
    alloc.vec.Vec.push (alloc.vec.Vec.new Usize) a ⦃ r => r.val = [a] ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]

theorem push_new_two (a b : Usize) :
    (do let p ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) a
        alloc.vec.Vec.push p b) ⦃ r => ids r = [a.val, b.val] ⦄ := by
  step as ⟨r, hr⟩
  have : r.val.length < Usize.max := by rw [hr]; simp; scalar_tac
  step as ⟨r2, hr2⟩
  simp [ids, hr, hr2]

theorem branch_flat_length (bs : List ir.program.Branch) :
    (bs.flatMap fun b => [b.condition.val, b.value.val]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- `parts_outside_bodies` gives `partsOut`. -/
theorem parts_outside_bodies_spec (n : ir.program.Node) (h : (partsOut n).length < Usize.max) :
    eval.context.parts_outside_bodies n ⦃ r => ids r = partsOut n ⦄ := by
  unfold eval.context.parts_outside_bodies
  cases n with
  | Boolean b => simp [partsOut, ids]
  | Number r => simp [partsOut, ids]
  | Text v => simp [partsOut, ids]
  | Given l fb =>
    cases fb with
    | none => simp [partsOut, ids]
    | some e => simpa [partsOut] using push_new e
  | SelfInstance => simp [partsOut, ids]
  | Name _ => simp [partsOut, ids]
  | Binder _ => simp [partsOut, ids]
  | Project e _ _ _ => simpa [partsOut] using push_new e
  | Apply d n args =>
    simp only [partsOut, List.length_map] at h
    simpa [partsOut] using apply_loop_spec args (by omega)
  | Unit fs =>
    simp only [partsOut, List.length_map] at h
    simpa [partsOut] using factors_loop_spec fs (by omega)
  | Prim o es =>
    simp only [partsOut, ids, List.length_map] at h
    exact spec_mono (loop2_spec es (by omega)) (by intro r hr; simp [ids, partsOut, hr])
  | Range a b => simpa [partsOut] using push_new_two a b
  | Lower e => simpa [partsOut] using push_new e
  | Upper e => simpa [partsOut] using push_new e
  | Member a b => simpa [partsOut] using push_new_two a b
  | And es =>
    simp only [partsOut, ids, List.length_map] at h
    exact spec_mono (loop3_spec es (by omega)) (by intro r hr; simp [ids, partsOut, hr])
  | Or es =>
    simp only [partsOut, ids, List.length_map] at h
    exact spec_mono (loop4_spec es (by omega)) (by intro r hr; simp [ids, partsOut, hr])
  | Choose d bs t =>
    simp only [partsOut, List.length_cons, branch_flat_length] at h
    refine spec_bind (push_new_val d) ?_
    intro p hp
    refine spec_mono (branches_loop_spec bs p (by rw [hp]; simp; omega)) ?_
    intro r hr
    simp [ids, hr, hp, partsOut, List.map_flatMap]
  | Violate g es t =>
    simp only [partsOut, ids, List.length_map] at h
    exact spec_mono (loop6_spec es (by omega)) (by intro r hr; simp [ids, partsOut, hr])
  | List es t =>
    simp only [partsOut, ids, List.length_map] at h
    exact spec_mono (loop7_spec es (by omega)) (by intro r hr; simp [ids, partsOut, hr])
  | Append a b => simpa [partsOut] using push_new_two a b
  | Map l b => simpa [partsOut] using push_new l
  | Filter l b => simpa [partsOut] using push_new l
  | «Sort» l b d => simpa [partsOut] using push_new l
  | Find l b => simpa [partsOut] using push_new l
  | Any l b => simpa [partsOut] using push_new l
  | All l b => simpa [partsOut] using push_new l
  | Sum l b t => simpa [partsOut] using push_new l
  | Product l b => simpa [partsOut] using push_new l
  | Top a b => simpa [partsOut] using push_new_two a b
  | First e => simpa [partsOut] using push_new e
  | Last e => simpa [partsOut] using push_new e
  | Unique e => simpa [partsOut] using push_new e
  | Index e => simpa [partsOut] using push_new e
  | Lookup t ks =>
    simp only [partsOut, ids, List.length_cons, List.length_map] at h
    refine spec_bind (push_new_val t) ?_
    intro p hp
    refine spec_mono (loop8_spec ks p (by rw [hp]; simp; omega)) ?_
    intro r hr
    simp [ids, hr, hp, partsOut]
  | SizeOf m u => simp [partsOut, ids]

end Lemma.Link.Encode
