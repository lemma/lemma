module
public import Proofs.Encode.IntakeKey

/-! `rows_made` and `weight` against the clauses of `Ctx.Intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- Every row that a key passes through is of a list for which the request gives that many rows
(the second clause of `Ctx.Intake`, for one key). -/
def RowsMade (req : Key → Option ReqVal) (k : Key) : Prop :=
  ∀ q l j rest, k = q ++ [.label l, .position j] ++ rest →
    ∃ n, req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

/-- The condition at the position `t` of a key. -/
def RowsAt (req : Key → Option ReqVal) (k : Key) (t : Nat) : Prop :=
  ∀ l j, k[t]? = some (.label l) → k[t + 1]? = some (.position j) →
    ∃ n, req (k.take (t + 1)) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

theorem rowsMade_iff (req : Key → Option ReqVal) (k : Key) :
    RowsMade req k ↔ ∀ t, t + 1 < k.length → RowsAt req k t := by
  constructor
  · intro h t ht l j hl hj
    have ht0 : t < k.length := by omega
    have hl' : k[t] = .label l := by
      rw [List.getElem?_eq_getElem ht0] at hl; simpa using hl
    have hj' : k[t + 1] = .position j := by
      rw [List.getElem?_eq_getElem ht] at hj; simpa using hj
    have hdec : k = k.take t ++ [.label l, .position j] ++ k.drop (t + 2) := by
      conv_lhs => rw [← List.take_append_drop t k]
      rw [List.drop_eq_getElem_cons ht0, hl', List.drop_eq_getElem_cons ht, hj']
      simp
    have htk : k.take (t + 1) = k.take t ++ [.label l] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht0, hl']; rfl
    rw [htk]
    exact h (k.take t) l j (k.drop (t + 2)) hdec
  · intro h q l j rest hk
    have hlen : q.length + 1 < k.length := by rw [hk]; simp
    have hl : k[q.length]? = some (.label l) := by rw [hk]; simp
    have hj : k[q.length + 1]? = some (.position j) := by rw [hk]; simp
    have htk : k.take (q.length + 1) = q ++ [.label l] := by
      rw [hk]; simp [List.take_append]
    have := h q.length hlen l j hl hj
    rw [htk] at this
    exact this

theorem rows_loop_spec {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap.cells.val) (segs : alloc.vec.Vec eval.heap.Seg)
    (k : Key) (hs : List.Forall₂ SegRep segs.val k) {req : Key → Option ReqVal}
    (hr : RequestRep heap.cells.val ctx.request req)
    (hpre : ∀ i ≤ k.length, ∃ q, PathRep heap.cells.val q (k.take i))
    (hlt : segs.val.length < Usize.max) :
    eval.intake.rows_made_loop ctx heap segs true 0#usize ⦃ r => r.2 = heap ∧
      (r.1 = true ↔ RowsMade req k) ⦄ := by
  unfold eval.intake.rows_made_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.context.Ctx × eval.heap.Heap × Bool × Usize) =>
      if q.2.2.1 = true then segs.val.length - q.2.2.2.val + 1 else 0)
    (inv := fun q => q.1 = ctx ∧ q.2.1 = heap ∧
      (q.2.2.1 = true → q.2.2.2.val ≤ segs.val.length ∧
        ∀ t < q.2.2.2.val, t + 1 < k.length → RowsAt req k t) ∧
      (q.2.2.1 = false → ¬ RowsMade req k))
  · rintro ⟨c1, h1, ok1, i⟩ ⟨rfl, rfl, hT, hF⟩
    simp only at hT hF ⊢
    unfold eval.intake.rows_made_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨trivial, fun h => h.elim, fun hrm => absurd hrm (hF rfl)⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hi, hcond⟩ := hT rfl
      step as ⟨i1, hi1⟩
      by_cases hc : i1 < alloc.vec.Vec.len segs
      · have hc' : i1.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hc
        have hlk : segs.val.length = k.length := hs.length_eq
        have hil : i.val < segs.val.length := by omega
        simp only [hc, ↓reduceIte]
        step as ⟨sg, hsg⟩
        have hik : i.val < k.length := by omega
        have hik1 : i.val + 1 < k.length := by omega
        have hseg := forall₂_getElem?' hs i.val
        have hsl : segs.val[i.val]? = some sg := by rw [List.getElem?_eq_getElem hil, hsg]
        have hkl : k[i.val]? = some (k[i.val]'hik) := List.getElem?_eq_getElem hik
        rw [hsl, hkl] at hseg
        have hik1' : k[i.val + 1]? = some (k[i.val + 1]'hik1) := List.getElem?_eq_getElem hik1
        have hseg1 := forall₂_getElem?' hs (i.val + 1)
        have hc1 : i.val + 1 < segs.val.length := by omega
        have hsl1 : segs.val[i.val + 1]? = some (segs.val[i.val + 1]'hc1) :=
          List.getElem?_eq_getElem hc1
        have hi1v : i1.val = i.val + 1 := hi1
        rw [hsl1, hik1'] at hseg1
        have hrows_vac : ∀ g1 : Segment, k[i.val]'hik = g1 → (∀ l, g1 ≠ .label l) → RowsAt req k i.val := by
          intro g1 hg hn l j hl _
          rw [List.getElem?_eq_getElem hik] at hl
          simp only [Option.some.injEq] at hl
          exact absurd (hg ▸ hl) (hn l)
        refine spec_bind (Pₘ := fun r => r.1 = c1 ∧ r.2.1 = h1 ∧
          (r.2.2 = true ↔ RowsAt req k i.val)) ?_ ?_
        · cases sg with
          | Label l =>
            have hlab : k[i.val]'hik = Segment.label l.val := by
              revert hseg
              generalize k[i.val]'hik = g
              cases g <;> simp [SegRep, NatRep]
              intro h _; exact h.symm
            simp only []
            step as ⟨s1, hs1⟩
            have hs1' : segs.val[i.val + 1]'hc1 = s1 := by
              have h2 := hs1.symm
              simp only [hi1v] at h2
              exact h2
            rw [hs1'] at hseg1
            cases s1 with
            | Label l2 =>
              simp only [spec_ok]
              refine ⟨trivial, trivial, ⟨fun _ => ?_, fun _ => trivial⟩⟩
              intro l' j hl hj
              rw [hik1'] at hj
              simp only [Option.some.injEq] at hj
              rw [hj] at hseg1
              simp [SegRep] at hseg1
            | Application n2 =>
              simp only [spec_ok]
              refine ⟨trivial, trivial, ⟨fun _ => ?_, fun _ => trivial⟩⟩
              intro l' j hl hj
              rw [hik1'] at hj
              simp only [Option.some.injEq] at hj
              rw [hj] at hseg1
              simp [SegRep] at hseg1
            | Position j2 =>
              have hpos : k[i.val + 1]'hik1 = Segment.position j2.val := by
                revert hseg1
                generalize k[i.val + 1]'hik1 = g
                cases g <;> simp [SegRep, NatRep]
                intro h _; exact h.symm
              simp only []
              refine spec_bind (path_of_prefix_known _ hw (alloc.vec.Vec.deref segs) k
                (by simpa [alloc.vec.Vec.deref] using hs) i1
                (by simp [alloc.vec.Vec.deref]; omega)
                (fun t ht => hpre t (by omega))) ?_
              rintro ⟨lk, h2⟩ ⟨rfl, hlkp⟩
              simp only []
              have hk1 : k.take i1.val = k.take (i.val + 1) := by rw [hi1v]
              rw [hk1] at hlkp
              refine spec_bind (given_request_lookup hw hr hlkp) ?_
              intro o ho
              have hlab : k[i.val]'hik = Segment.label l.val := by
                revert hseg
                generalize k[i.val]'hik = g
                cases g <;> simp [SegRep, NatRep]
                intro h _; exact h.symm
              have hRA : RowsAt req k i.val ↔ ∃ n, req (k.take (i.val + 1)) = some (.rows n) ∧
                  1 ≤ j2.val ∧ j2.val ≤ n := by
                constructor
                · intro h
                  exact h l.val j2.val (by rw [List.getElem?_eq_getElem hik, hlab])
                    (by rw [List.getElem?_eq_getElem hik1, hpos])
                · intro h l' j hl hj
                  rw [List.getElem?_eq_getElem hik, hlab] at hl
                  rw [List.getElem?_eq_getElem hik1, hpos] at hj
                  simp only [Option.some.injEq, Segment.label.injEq, Segment.position.injEq] at hl hj
                  subst hl; subst hj
                  exact h
              refine spec_bind (Pₘ := fun r => r.1 = c1.request ∧ r.2.1 = h2 ∧
                (r.2.2 = true ↔ RowsAt req k i.val)) ?_ ?_
              · rcases ho with ⟨rfl, hnone⟩ | ⟨v, x, rfl, hv, hsome⟩
                · simp only [spec_ok]
                  refine ⟨trivial, trivial, ⟨fun h => by simp at h, fun hra => ?_⟩⟩
                  obtain ⟨n, hn, _⟩ := hRA.mp hra
                  rw [hnone] at hn; cases hn
                · have hvl : v.val < c1.request.values.val.length := by
                    cases hv <;> rename_i hh <;> exact (List.getElem?_eq_some_iff.mp hh).1
                  simp only []
                  step as ⟨rv, hrv⟩
                  have hvv : c1.request.values.val[v.val]? = some rv := by
                    rw [List.getElem?_eq_getElem hvl, hrv]
                  cases hv with
                  | bool h =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | num h _ _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | text h _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | amount h _ _ _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | ratio h _ _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | range h _ _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | list h _ =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    simp only [Std.bind_ok]
                    show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                    simp only [spec_ok]
                    refine ⟨trivial, trivial, ⟨fun h' => by simp at h', fun hra => ?_⟩⟩
                    obtain ⟨n, hn, _⟩ := hRA.mp hra
                    rw [hsome] at hn; cases hn
                  | @rows _ n nl h hn =>
                    have e := Option.some.inj (hvv.symm.trans h)
                    subst e
                    have hj1' : (1#usize ≤ j2) ↔ 1 ≤ j2.val := by simp
                    by_cases hj1 : 1#usize ≤ j2
                    · simp only [hj1, ↓reduceIte, Std.bind_ok]
                      show (ok (c1.request, h2, decide (j2 ≤ n)) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                      simp only [spec_ok]
                      refine ⟨trivial, trivial, ?_⟩
                      rw [hRA]
                      constructor
                      · intro h
                        have h' : j2 ≤ n := by simpa using h
                        exact ⟨nl, hsome, hj1'.mp hj1, by have := hn.1; have h'' : j2.val ≤ n.val := h'; omega⟩
                      · rintro ⟨n', hn', _, hle⟩
                        rw [hsome] at hn'
                        simp only [Option.some.injEq, ReqVal.rows.injEq] at hn'
                        subst hn'
                        have : j2.val ≤ n.val := by have := hn.1; omega
                        simpa using this
                    · simp only [hj1, ↓reduceIte, Std.bind_ok]
                      show (ok (c1.request, h2, false) : Result (eval.request.Request × eval.heap.Heap × Bool)) ⦃ _ ⦄
                      simp only [spec_ok]
                      refine ⟨trivial, trivial, ⟨fun h => by simp at h, fun hra => ?_⟩⟩
                      obtain ⟨n', _, h1, _⟩ := hRA.mp hra
                      exact (hj1 (hj1'.mpr h1)).elim
              · rintro ⟨r, h, b⟩ ⟨rfl, rfl, hb⟩
                show (ok (c1, h, b) : Result _) ⦃ _ ⦄
                simp only [spec_ok]
                exact ⟨trivial, trivial, hb⟩
          | Application n =>
            simp only [spec_ok]
            refine ⟨trivial, trivial, ⟨fun _ => hrows_vac _ rfl ?_, fun _ => trivial⟩⟩
            intro l h
            rw [h] at hseg; simp [SegRep] at hseg
          | Position j =>
            simp only [spec_ok]
            refine ⟨trivial, trivial, ⟨fun _ => hrows_vac _ rfl ?_, fun _ => trivial⟩⟩
            intro l h
            rw [h] at hseg; simp [SegRep] at hseg
        · rintro ⟨c2, h2, ok2⟩ ⟨rfl, rfl, hok2⟩
          show (ok (cont (c2, h2, ok2, i1)) : Result _) ⦃ _ ⦄
          simp only [spec_ok]
          refine ⟨trivial, trivial, fun hok => ⟨by omega, fun t ht ht1 => ?_⟩, fun hok => ?_, ?_⟩
          · by_cases hti : t < i.val
            · exact hcond t hti ht1
            · have : t = i.val := by omega
              subst this
              exact hok2.mp hok
          · intro hrm
            have := ((rowsMade_iff _ _).mp hrm) i.val hik1
            have := hok2.mpr this
            simp [hok] at this
          · by_cases hok : ok2 = true
            · simp only [hok, ↓reduceIte]; omega
            · have hf : ok2 = false := by simpa using hok
              subst hf; simp
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : segs.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hc
        have hlk : segs.val.length = k.length := hs.length_eq
        refine ⟨trivial, ?_⟩
        exact ⟨fun _ => (rowsMade_iff _ _).mpr (fun t ht => hcond t (by omega) ht), fun _ => trivial⟩
  · exact ⟨rfl, rfl, fun _ => ⟨by simp, fun t ht => by simp at ht⟩, fun h => by simp at h⟩

theorem rows_made_agree {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap.cells.val) (key : Usize) (k : Key)
    {req : Key → Option ReqVal} (hr : RequestRep heap.cells.val ctx.request req)
    (hp : PathRep heap.cells.val key.val k) :
    eval.intake.rows_made ctx heap key ⦃ r => r.2 = heap ∧ (r.1 = true ↔ RowsMade req k) ⦄ := by
  unfold eval.intake.rows_made
  refine spec_bind (path_segments_spec heap hw key k hp) ?_
  intro segs ⟨hs, hsl⟩
  have hlt := pathRep_lt hp
  exact rows_loop_spec ctx heap hw segs k hs hr (pathRep_prefixes hp)
    (by have := heap.cells.property; omega)

end Lemma.Link.Encode
