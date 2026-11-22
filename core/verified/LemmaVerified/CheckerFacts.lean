import LemmaVerified.CheckerNeeds

/-!
# Proof 2: the facts the bounds read

`check.passes_of` finds the pass-through globals (`passC`, `LemmaCore.passOf`),
`check.insts_of` the instance definitions of every term's type, and `check.shapes`
accepts only programs where every binding of a pass-through global applies its
definition (`ShapesOK`). `check.reach_of` marks the terms evaluated in a context
(`ReachOK`): its roots and everything they evaluate in that context.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

theorem zeros_spec (n : Usize) : ∃ v, check.zeros n = ok v ∧ v.val.length = n.val := by
  unfold check.zeros alloc.vec.from_elem
  refine ⟨_, by simp [list_clone_eq clone_usize_lawful]; rfl, ?_⟩
  simp

/-! ## Pass-through globals -/

theorem same_ids_true (a b : Slice Usize) (h : a.val = b.val) : check.same_ids a b = ok true := by
  unfold check.same_ids check.same_ids_loop
  have hlen : a.val.length = b.val.length := by rw [h]
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.same_ids_loop.body a b p.1 p.2) a.val.length id
    (fun _ same => same = true)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len a := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i a.val.length hi (by scalar_tac)
      have hib : i.val < b.val.length := by omega
      have he : (a.val[i.val]).val = (b.val[i.val]).val := by simp [h]
      refine ⟨true, j, ?_, hjv, rfl⟩
      simp only [check.same_ids_loop.body, hi', hinv, slice_index a i hi, slice_index b i hib, hj,
        ite_true, bind_ok]
      split
      · rename_i hne
        simp only [bne_iff_ne, ne_eq] at hne
        exact absurd ((usize_eq_iff _ _).2 he) hne
      · simp)
    (by
      intro i st hi
      have : ¬ (i < Slice.len a) := by simp; omega
      simp [check.same_ids_loop.body, this])
    0#usize (decide (Slice.len a = Slice.len b)) (by simp [usize_eq_iff, hlen]) (by simp)
  rw [hl, hi]; rfl

theorem same_ids_full (a b : Slice Usize) : check.same_ids a b = ok (decide (a.val = b.val)) := by
  by_cases h : a.val = b.val
  · rw [same_ids_true a b h]; simp [h]
  · obtain ⟨r, hr, hri⟩ := same_ids_eq a b
    rw [hr]
    cases r with
    | true => exact absurd (hri rfl) h
    | false => simp [h]

/-- The definition of a pass-through global `g`, as `check.pass_of` finds it: the root
binding is `d()` with no arguments and no bindings, of type `inst [d]`. -/
def passC (P : program.Program S) (g : Usize) : Option Usize :=
  match P.implicits.val[g.val]? with
  | some ig => match ig.root with
    | .Global a => match P.terms.val[a.val]? with
      | some (.Apply d _ args provides callees) =>
        if args.val = [] ∧ provides.val = [] ∧ callees.val = [] ∧ ig.ty.lists.val = 0 then
          match ig.ty.base with
          | .Inst ds => if ds.val = [d] then some d else none
          | _ => none
        else none
      | _ => none
    | _ => none
  | none => none

theorem pass_of_spec (P : program.Program S) (g : Usize) (hg : g.val < P.implicits.val.length)
    (ha : ∀ a, P.implicits.val[g.val].root = .Global a → a.val < P.terms.val.length) :
    check.pass_of P g = ok (passC P g) := by
  unfold check.pass_of passC
  simp only [vec_index _ _ hg, bind_ok, List.getElem?_eq_getElem hg]
  generalize hig : P.implicits.val[g.val] = ig at ha
  rcases ig with ⟨root, ty⟩
  cases root with
  | Now => rfl
  | Effective => rfl
  | Global a =>
    have hal := ha a rfl
    simp only [vec_index _ _ hal, bind_ok, List.getElem?_eq_getElem hal]
    generalize P.terms.val[a.val] = tm
    cases tm
    case Apply d nm args provides callees =>
      simp only [is_empty_eq, bind_ok]
      by_cases h1 : args.val = []
      · by_cases h2 : provides.val = []
        · by_cases h2' : callees.val = []
          · by_cases h3 : ty.lists = 0#usize
            · have h3' : ty.lists.val = 0 := by rw [h3]; rfl
              simp only [h1, h2, h2', h3, List.isEmpty_nil, ite_true, true_and]
              cases ty.base with
              | Bool => rfl
              | Scalar k => rfl
              | Measure f sz => rfl
              | Inst ds =>
                simp only [lift, bind_ok, same_ids_full, deref_val]
                have hv : (Array.to_slice (Array.make 1#usize [d])).val = [d] := by
                  simp [Array.to_slice, Array.make]
                rw [hv]
                by_cases h4 : ds.val = [d] <;> simp [h4]
            · have h3' : ¬ ty.lists.val = 0 := fun he => h3 ((usize_eq_iff _ _).2 he)
              simp [h1, h2, h2', h3']
          · simp [h1, h2, h2']
        · simp [h1, h2]
      · simp [h1]
    all_goals rfl

theorem passes_of_spec (P : program.Program S)
    (ha : ∀ g (hg : g < P.implicits.val.length) a, P.implicits.val[g].root = .Global a →
      a.val < P.terms.val.length) :
    ∃ v, check.passes_of P = ok v ∧ v.val.length = P.implicits.val.length ∧
      ∀ g : Usize, g.val < P.implicits.val.length → v.val[g.val]! = passC P g := by
  unfold check.passes_of check.passes_of_loop
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.passes_of_loop.body P p.1 p.2)
    P.implicits.val.length id
    (fun i (v : alloc.vec.Vec (Option Usize)) => v.val.length = i ∧
      ∀ g : Usize, g.val < i → v.val[g.val]! = passC P g)
    (by
      intro i v hi ⟨h1, h2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
      have hmax : v.val.length < Usize.max := by have := P.implicits.property; omega
      obtain ⟨w, hw, hwv⟩ := push_eq v (passC P i) hmax
      refine ⟨w, nx, by simp [check.passes_of_loop.body, hi, pass_of_spec P i hi (ha i.val hi), hw, hnx],
        hnxv, by simp [hwv, h1], fun g hg => ?_⟩
      rw [hwv]
      by_cases hgi : g.val < i.val
      · rw [get_append_lt _ _ _ (by omega)]; exact h2 g hgi
      · have : g = i := (usize_eq_iff _ _).2 (by omega)
        subst this
        exact get_len_append _ _ _ h1)
    (by
      intro i st hi
      have : ¬ (i.val < P.implicits.val.length) := by omega
      simp [check.passes_of_loop.body, this])
    0#usize (alloc.vec.Vec.new _) ⟨by simp, fun g hg => by simp at hg⟩ (by simp)
  exact ⟨st, hl, hi.1, fun g hg => hi.2 g hg⟩

/-- The context of the bindings of implicit `g` (`check.ctx_of`, `LemmaCore.ptOf`). -/
def ctxOf (passes : List (Option Usize)) (g : Usize) : Option Usize :=
  if (passes[g.val]!).isSome then some g else none

theorem ctx_of_eq (passes : Slice (Option Usize)) (g : Usize) (hg : g.val < passes.val.length) :
    check.ctx_of passes g = ok (ctxOf passes.val g) := by
  unfold check.ctx_of ctxOf
  simp only [slice_index passes g hg, bind_ok, get!_eq _ _ hg, core.option.Option.is_some]
  split <;> simp_all

theorem same_ctx_eq (a b : Option Usize) : check.same_ctx a b = ok (decide (a = b)) := by
  unfold check.same_ctx
  cases a with
  | none => cases b <;> simp
  | some x => cases b with
    | none => simp
    | some y => simp

/-! ## Instance definitions -/

theorem insts_of_spec (syns : Slice check.Syn) :
    ∃ v, check.insts_of syns = ok v ∧ v.val.length = syns.val.length ∧
      ∀ r (h : r < syns.val.length), ∃ h' : r < v.val.length, check.inst_defs syns.val[r] = ok v.val[r] := by
  unfold check.insts_of check.insts_of_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.insts_of_loop.body p.1 p.2) syns id
    (fun i (v : alloc.vec.Vec (Option (alloc.vec.Vec Usize))) => v.val.length = i ∧
      ∀ r (h : r < i) (h2 : r < syns.val.length), ∃ h' : r < v.val.length,
        check.inst_defs syns.val[r] = ok v.val[r])
    (by
      intro i v hi ⟨h1, h2⟩
      obtain ⟨o, ho, -⟩ := inst_defs_spec syns.val[i]
      have hmax : v.val.length < Usize.max := by have := syns.property; omega
      obtain ⟨w, hw, hwv⟩ := push_eq v o hmax
      refine ⟨w, by simp [check.insts_of_loop.body, next_lt syns i hi, ho, hw], by simp [hwv, h1],
        fun r hr hr2 => ?_⟩
      have hrw : r < w.val.length := by rw [hwv]; simp; omega
      refine ⟨hrw, ?_⟩
      by_cases hri : r < i
      · obtain ⟨h', hh⟩ := h2 r hri hr2
        rw [hh]
        congr 1
        simp only [hwv]
        rw [List.getElem_append_left]
      · have : r = i := by omega
        subst this
        simp only [hwv]
        rw [List.getElem_append_right (by omega)]
        simp [h1, ho])
    (by intro i st hi; simp [check.insts_of_loop.body, next_ge syns i hi])
    0 (alloc.vec.Vec.new _) ⟨by simp, fun r hr => by omega⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun r h => hi.2 r h h⟩

/-! ## Shapes of bindings of pass-through globals -/

/-- A binding of implicit `b.1` by term `b.2` that the checker accepts: for a
pass-through global of definition `d`, an application of `d`. -/
def ShapeOK (P : program.Program S) (passes : List (Option Usize)) (b : Usize × Usize) : Prop :=
  ∀ d, passes[b.1.val]! = some d → ∃ nm args provides callees, P.terms.val[b.2.val]? = some (.Apply d nm args provides callees)

/-- What `check.shapes` establishes. -/
structure ShapesOK (P : program.Program S) (passes : List (Option Usize)) : Prop where
  providers : ∀ d (hd : d < P.defs.val.length), ∀ b ∈ P.defs.val[d].providers.val, ShapeOK P passes b
  provides : ∀ t (ht : t < P.terms.val.length) d nm args provides callees, P.terms.val[t] = .Apply d nm args provides callees →
    ∀ b ∈ provides.val, ShapeOK P passes b

theorem binding_shape_step_ok (P : program.Program S) (g a : Usize) (passes : Slice (Option Usize))
    (t : Usize) (hg : g.val < passes.val.length) (ha : a.val < P.terms.val.length) :
    ∃ r, check.binding_shape_step (.Ok ()) P g a passes t = ok r ∧
      (r = .Ok () → ShapeOK P passes.val (g, a)) := by
  unfold check.binding_shape_step
  simp only [branch_ok, bind_ok, slice_index passes g hg]
  rcases hp : passes.val[g.val] with _ | rd
  · refine ⟨_, rfl, fun _ => ?_⟩
    intro d hd
    simp [get!_eq _ _ hg, hp] at hd
  · simp only [vec_index _ _ ha, bind_ok]
    rcases htm : P.terms.val[a.val] with _ | _ | _ | _ | _ | _ | _ | ⟨d, nm, args, provides⟩
    all_goals try exact ⟨_, rfl, fun h => by simp at h⟩
    by_cases hd : d = rd
    · refine ⟨.Ok (), by simp [hd], fun _ => ?_⟩
      intro d' hd'
      simp only [get!_eq _ _ hg, hp, Option.some.injEq] at hd'
      subst hd' hd
      exact ⟨nm, args, provides, by simp [List.getElem?_eq_getElem ha, htm]⟩
    · exact ⟨_, by simp [hd]; rfl, fun h => by simp at h⟩

@[simp] theorem binding_shape_step_err (P : program.Program S) (e : check.Rejection) (g a : Usize)
    (passes : Slice (Option Usize)) (t : Usize) :
    check.binding_shape_step (.Err e) P g a passes t = ok (.Err e) := by
  simp [check.binding_shape_step]

theorem binding_shape_spec (P : program.Program S) (bs : Slice (Usize × Usize)) (passes : Slice (Option Usize))
    (t : Usize) (hb : ∀ b ∈ bs.val, b.1.val < passes.val.length ∧ b.2.val < P.terms.val.length) :
    ∃ r, check.binding_shape P bs passes t = ok r ∧ (r = .Ok () → ∀ b ∈ bs.val, ShapeOK P passes.val b) := by
  unfold check.binding_shape check.binding_shape_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.binding_shape_loop.body P passes t p.1 p.2) bs id
    (fun i (_ : Unit) => ∀ b ∈ bs.val.take i, ShapeOK P passes.val b)
    (by
      intro i u hi h
      have hbi := hb _ (List.getElem_mem hi)
      rcases hbe : bs.val[i] with ⟨g, a⟩
      rw [hbe] at hbi
      obtain ⟨x, hx, hxi⟩ := binding_shape_step_ok P g a passes t hbi.1 hbi.2
      refine ⟨x, by simp [check.binding_shape_loop.body, next_lt bs i hi, hbe, hx], fun u' hu => ?_⟩
      intro b hbm
      rcases (mem_take_succ bs.val i hi b).1 hbm with hbm | rfl
      · exact h b hbm
      · rw [hbe]; exact hxi (by cases u'; exact hu))
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.binding_shape_loop.body, next_lt bs i hi, bind_ok]
      rcases bs.val[i] with ⟨g, a⟩
      simp)
    (by intro i st hi; simp [check.binding_shape_loop.body, next_ge bs i hi])
    () (by simp)
  refine ⟨r, hl, fun h b hbm => hr () h b (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

/-- The indices the facts passes read, which the term and member passes establish. -/
structure FactsPre (P : program.Program S) : Prop where
  params : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val,
    (∀ a, pd.default = some a → a.val < P.terms.val.length) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < P.terms.val.length
  results : ∀ d (hd : d < P.defs.val.length), ∀ rd ∈ P.defs.val[d].results.val, rd.body.val < P.terms.val.length
  providers : ∀ d (hd : d < P.defs.val.length), ∀ pv ∈ P.defs.val[d].providers.val,
    pv.1.val < P.implicits.val.length ∧ pv.2.val < P.terms.val.length
  globals : ∀ g (hg : g < P.implicits.val.length) a, P.implicits.val[g].root = .Global a →
    a.val < P.terms.val.length
  applies : ∀ t (ht : t < P.terms.val.length) d nm args provides callees,
    P.terms.val[t] = .Apply d nm args provides callees → d.val < P.defs.val.length ∧
      (∀ b ∈ args.val, (∀ hd : d.val < P.defs.val.length, b.1.val < P.defs.val[d.val].params.val.length) ∧
        b.2.val < t) ∧
      ∀ b ∈ provides.val, b.1.val < P.implicits.val.length ∧ b.2.val < t
  kids : ∀ t (ht : t < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[t], k.1.val < t
  origins : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val, ∀ a, pd.origin = some a →
    a.val < P.terms.val.length
  families : ∀ f (hf : f < P.families.val.length), P.families.val[f].owner.val < P.defs.val.length ∧
    ∀ (u : Nat) a, P.families.val[f].units.val[u]? = some (.Term a) → a.val < P.terms.val.length
  measures : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val, ∀ f sz,
    measOfP pd.ty = some (f, sz) → f.val < P.families.val.length

theorem term_shape_spec (P : program.Program S) (hpre : FactsPre P) (t : Usize) (passes : Slice (Option Usize))
    (hp : passes.val.length = P.implicits.val.length) (ht : t.val < P.terms.val.length) :
    ∃ r, check.term_shape P t passes = ok r ∧ (r = .Ok () → ∀ d nm args provides callees,
      P.terms.val[t.val] = .Apply d nm args provides callees → ∀ b ∈ provides.val, ShapeOK P passes.val b) := by
  unfold check.term_shape
  simp only [vec_index _ _ ht, bind_ok]
  rcases hte : P.terms.val[t.val] with _ | _ | _ | _ | _ | _ | _ | ⟨d, nm, args, provides, callees⟩
  all_goals try exact ⟨_, rfl, fun _ d nm args provides callees h => by cases h⟩
  obtain ⟨-, -, hpv⟩ := hpre.applies t.val ht d nm args provides callees hte
  obtain ⟨r, hr, hri⟩ := binding_shape_spec P (alloc.vec.Vec.deref provides) passes t
    (fun b hb => by have := hpv b (by simpa using hb); exact ⟨by omega, by omega⟩)
  refine ⟨r, hr, fun h d' nm' args' provides' callees' he b hb => ?_⟩
  simp only [program.Term.Apply.injEq] at he
  obtain ⟨-, -, -, rfl, -⟩ := he
  exact hri h b (by simpa using hb)

theorem shapes_spec (P : program.Program S) (hpre : FactsPre P) (passes : Slice (Option Usize))
    (hp : passes.val.length = P.implicits.val.length) :
    ∃ r, check.shapes P passes = ok r ∧ (r = .Ok () → ShapesOK P passes.val) := by
  unfold check.shapes check.shapes_loop0 check.shapes_loop1
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.shapes_loop0.body P passes p.1 p.2) P.defs.val.length
    (fun st => (P.terms, P.defs, P.implicits, P.binders, P.names, P.families, st))
    (fun k (st : core.result.Result Unit check.Rejection) => st = .Ok () →
      ∀ d (hd' : d < k) (hd : d < P.defs.val.length), ∀ b ∈ P.defs.val[d].providers.val, ShapeOK P passes.val b)
    (by
      intro d st hd hst
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok d P.defs.val.length hd (by scalar_tac)
      cases st with
      | Err e =>
        exact ⟨.Err e, nx, by simp [check.shapes_loop0.body, hd, hnx], hnxv, fun h => by cases h⟩
      | Ok u =>
        obtain ⟨r, hr, hri⟩ := binding_shape_spec P (alloc.vec.Vec.deref P.defs.val[d.val].providers) passes 0#usize
          (fun b hb => by
            have := hpre.providers d.val hd b (by simpa using hb); exact ⟨by omega, this.2⟩)
        refine ⟨r, nx, by simp [check.shapes_loop0.body, hd, vec_index _ _ hd, hr, hnx], hnxv, fun h d' hd1 hd2 => ?_⟩
        by_cases hdd : d' < d.val
        · cases u; exact hst rfl d' hdd hd2
        · have : d' = d.val := by omega
          subst this
          intro b hb
          exact hri h b (by simpa using hb))
    (by
      intro d st hd
      have : ¬ (d.val < P.defs.val.length) := by omega
      simp [check.shapes_loop0.body, this])
    0#usize (.Ok ()) (fun _ d hd => by simp at hd) (by simp)
  simp only [hl, bind_ok]
  obtain ⟨st2, hl2, hi2⟩ := index_inv
    (fun p => check.shapes_loop1.body P.terms P.defs P.implicits P.binders P.names P.families passes p.1 p.2)
    P.terms.val.length id
    (fun k (st2 : core.result.Result Unit check.Rejection) => st2 = .Ok () →
      st = .Ok () ∧ ∀ t (ht' : t < k) (ht : t < P.terms.val.length) d nm args provides callees,
        P.terms.val[t] = .Apply d nm args provides callees → ∀ b ∈ provides.val, ShapeOK P passes.val b)
    (by
      intro t st2 ht hst
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok t P.terms.val.length ht (by scalar_tac)
      cases st2 with
      | Err e =>
        exact ⟨.Err e, nx, by simp [check.shapes_loop1.body, ht, hnx], hnxv, fun h => by cases h⟩
      | Ok u =>
        obtain ⟨r, hr, hri⟩ := term_shape_spec P hpre t passes hp ht
        refine ⟨r, nx, by simp [check.shapes_loop1.body, ht, hr, hnx], hnxv, fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hst (by cases u; rfl)
        refine ⟨h1, fun t' ht1 ht2 => ?_⟩
        by_cases htt : t' < t.val
        · exact h2 t' htt ht2
        · have : t' = t.val := by omega
          subst this
          exact hri h)
    (by
      intro t st2 ht
      have : ¬ (t.val < P.terms.val.length) := by omega
      simp [check.shapes_loop1.body, this])
    0#usize st (fun h => ⟨h, fun t ht => by simp at ht⟩) (by simp)
  refine ⟨st2, hl2, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi2 h
  exact ⟨fun d hd => hi h1 d hd hd, fun t ht => h2 t ht ht⟩

end LemmaVerified
