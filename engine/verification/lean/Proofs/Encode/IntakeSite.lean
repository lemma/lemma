module
public import Proofs.Encode.IntakePaths2
public import Proofs.Encode.IntakeRun

/-! `Ctx::site` against the instance sites of the evidence of the plan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- What the lookups of a context need: it stands for the program, its tables agree with the program
and the annotations, and the program is planned. -/
structure CtxAgree (ctx : eval.context.Ctx) (P : Program) (A : Annotations) : Prop where
  prog : ProgramRep ctx.program P
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  shaped : Shaped P A
  nodup : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup
  wf : TableSpec.PartsBelow ctx.program.exprs.nodes.val

/-- The part of a key at a boundary of the parts that were read cannot be read: no run. -/
theorem no_run_of_prefix {P : Program} {ev : Evidence} {d1 : Nat} {k : Key} {i : Nat}
    (hrun : Run P ev P.root (k.take i) d1) (hbad : ∀ q, ¬ Run P ev d1 (k.drop i) q) :
    ∀ q, ¬ Run P ev P.root k q := by
  intro q hq
  exact hbad q (hrun.prefix hq (by rw [List.take_append_drop]) |> fun h => by simpa using h)

theorem fail_position {P : Program} {ev : Evidence} {d1 : Nat} {k : Key} {i j : Nat}
    {rest : Key} (hrun : Run P ev P.root (k.take i) d1) (hd : k.drop i = .position j :: rest) :
    ∀ q, ¬ Run P ev P.root k q :=
  no_run_of_prefix hrun (fun q => by rw [hd]; exact Run.not_position)

theorem fail_label_end {P : Program} {ev : Evidence} {d1 : Nat} {k : Key} {i l : Nat}
    {rest : Key} (hrun : Run P ev P.root (k.take i) d1) (hd : k.drop i = .label l :: rest)
    (hr : ∀ j rest', rest ≠ .position j :: rest') : ∀ q, ¬ Run P ev P.root k q :=
  no_run_of_prefix hrun (fun q hq => by
    rw [hd] at hq
    obtain ⟨j, rest', _, _, _, hrest, _⟩ := hq.inv_label
    exact hr j rest' hrest)

theorem fail_label_bad {P : Program} {ev : Evidence} {d1 : Nat} {k : Key} {i l j : Nat}
    {rest : Key} (hrun : Run P ev P.root (k.take i) d1)
    (hd : k.drop i = .label l :: .position j :: rest)
    (hbad : ∀ f D m, P.definitions[d1]? = some D → D.member l = some m → m.expr.IsGiven →
      (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) → 1 ≤ j → False) :
    ∀ q, ¬ Run P ev P.root k q :=
  no_run_of_prefix hrun (fun q hq => by
    rw [hd] at hq
    obtain ⟨j', rest', f, D, m, hrest, hD, hm, hg, ht, hj, _⟩ := hq.inv_label
    simp only [List.cons.injEq, Segment.position.injEq] at hrest
    obtain ⟨rfl, _⟩ := hrest
    exact hbad f D m hD hm hg ht hj)

theorem fail_app_bad {P : Program} {ev : Evidence} {d1 : Nat} {k : Key} {i n : Nat}
    {rest : Key} (hrun : Run P ev P.root (k.take i) d1)
    (hd : k.drop i = .application n :: rest)
    (hbad : ∀ l f args, ev.application d1 n ≠ some (l, .apply f n args)) :
    ∀ q, ¬ Run P ev P.root k q :=
  no_run_of_prefix hrun (fun q hq => by
    rw [hd] at hq
    obtain ⟨l, f, args, ha, _⟩ := hq.inv_app
    exact hbad l f args ha)

/-- `Ctx::row_site`: the definition of the rows of a supplied list member, or none when the
member is no such list. -/
theorem row_site_agree {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) (d1 l : Usize) :
    eval.context.Ctx.row_site ctx d1 l ⦃ r =>
      (r = none → ∀ f D m, P.definitions[d1.val]? = some D → D.member l.val = some m →
        m.expr.IsGiven → (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) → False) ∧
      (∀ f, r = some f → ∃ D md, P.definitions[d1.val]? = some D ∧ D.member l.val = some md ∧
        md.expr.IsGiven ∧ (md.ty = .list (.inst {f.val}) ∨ md.ty = .list (.row f.val))) ⦄ := by
  unfold eval.context.Ctx.row_site
  refine spec_bind (given_member hca.prog hca.tables d1 l) ?_
  intro o ho
  cases hDl : P.definitions[d1.val]? with
  | none =>
    rw [hDl] at ho
    simp only at ho
    subst ho
    simp only [spec_ok]
    exact ⟨fun _ f D m h1 => (by cases h1), fun f h => (by simp at h)⟩
  | some D =>
    rw [hDl] at ho
    simp only at ho
    cases hmm : D.member l.val with
    | none =>
      rw [hmm] at ho
      simp only at ho
      subst ho
      simp only [spec_ok]
      exact ⟨fun _ f D' m h1 h2 => (by cases h1; rw [hmm] at h2; cases h2),
        fun f h => (by simp at h)⟩
    | some md =>
      rw [hmm] at ho
      simp only at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      refine spec_bind (is_given_agree _ m md hmr) ?_
      intro b hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        refine spec_mono (row_definition_agree m.ty md.ty hmr.2.1) ?_
        rintro o1 ⟨hn1, hs1'⟩
        refine ⟨fun h f D' m' h1 h2 _ h4 => ?_, fun f h => ?_⟩
        · cases h1; rw [hmm] at h2; cases h2
          exact hn1 h f h4
        · exact ⟨D, md, rfl, hmm, hb.mp hbt, hs1' f h⟩
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨fun _ f D' m' h1 h2 h3 _ => ?_, fun f h => (by simp at h)⟩
        cases h1; rw [hmm] at h2; cases h2
        exact hbt (hb.mpr h3)

theorem site_loop_spec (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (d : Usize) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (segs : alloc.vec.Vec eval.heap.Seg)
    {P : Program} {A : Annotations}
    (hca : CtxAgree ⟨⟨e, v, v1, d⟩, a, t, r⟩ P A) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k) (hd : d.val = P.root) :
    eval.context.Ctx.site_loop e v v1 d a t r segs d 0#usize true ⦃ x =>
      (x.2 = false → ∀ q, ¬ Run P (Evidence.ofPlan P A) P.root k q) ∧
      (x.2 = true → Run P (Evidence.ofPlan P A) P.root k x.1.val) ⦄ := by
  unfold eval.context.Ctx.site_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize × Bool) =>
      if q.2.2 = true then segs.val.length - q.2.1.val + 1 else 0)
    (inv := fun q => (q.2.2 = true → q.2.1.val ≤ segs.val.length ∧
        Run P (Evidence.ofPlan P A) P.root (k.take q.2.1.val) q.1.val) ∧
      (q.2.2 = false → ∀ q', ¬ Run P (Evidence.ofPlan P A) P.root k q'))
  · rintro ⟨d1, i, ok1⟩ ⟨hT, hF⟩
    simp only at hT hF ⊢
    unfold eval.context.Ctx.site_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨fun _ => hF rfl, fun h => by simp at h⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hi, hrun⟩ := hT rfl
      by_cases hc : i < alloc.vec.Vec.len segs
      · have hc' : i.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨sg, hsg⟩
        have hik : i.val < k.length := by have := hs.length_eq; omega
        have hseg := forall₂_getElem?' hs i.val
        have hsl : segs.val[i.val]? = some sg := by rw [List.getElem?_eq_getElem hc', hsg]
        have hkl : k[i.val]? = some (k[i.val]'hik) := List.getElem?_eq_getElem hik
        rw [hsl, hkl] at hseg
        cases sg with
        | Label l =>
          have hlab : k[i.val]'hik = Segment.label l.val := by
            revert hseg
            generalize k[i.val]'hik = g
            cases g <;> simp [SegRep, NatRep, WordRep]
            intro h _; exact h.symm
          have hdrop : k.drop i.val = Segment.label l.val :: k.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons hik, hlab]
          simp only []
          step as ⟨i2, hi2⟩
          by_cases hc2 : i2 < alloc.vec.Vec.len segs
          · have hc2' : i2.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hc2
            have hi2v : i2.val = i.val + 1 := hi2
            simp only [hc2, ↓reduceIte,]
            step as ⟨s1, hs1⟩
            have hik2 : i.val + 1 < k.length := by have := hs.length_eq; omega
            have hseg2 := forall₂_getElem?' hs (i.val + 1)
            have hsl2 : segs.val[i.val + 1]? = some s1 := by
              rw [← hi2v, List.getElem?_eq_getElem hc2', hs1]
            have hkl2 : k[i.val + 1]? = some (k[i.val + 1]'hik2) := List.getElem?_eq_getElem hik2
            rw [hsl2, hkl2] at hseg2
            have hdrop2 : k.drop (i.val + 1) = (k[i.val + 1]'hik2) :: k.drop (i.val + 2) := by
              rw [List.drop_eq_getElem_cons hik2]
            cases s1 with
            | Label l2 =>
              simp only [spec_ok]
              refine ⟨fun h => by simp at h, fun _ => fail_label_end hrun (rest := k.drop (i.val + 1))
                hdrop (fun j rest' h => ?_), by simp⟩
              rw [hdrop2] at h
              revert hseg2
              generalize k[i.val + 1]'hik2 = g at h
              injection h with h1 _
              subst h1
              simp [SegRep]
            | Application n2 =>
              simp only [spec_ok]
              refine ⟨fun h => by simp at h, fun _ => fail_label_end hrun (rest := k.drop (i.val + 1))
                hdrop (fun j rest' h => ?_), by simp⟩
              rw [hdrop2] at h
              revert hseg2
              generalize k[i.val + 1]'hik2 = g at h
              injection h with h1 _
              subst h1
              simp [SegRep]
            | Position j2 =>
              have hpos : k[i.val + 1]'hik2 = Segment.position j2.val := by
                revert hseg2
                generalize k[i.val + 1]'hik2 = g
                cases g <;> simp [SegRep, NatRep, WordRep]
                intro h _; exact h.symm
              rw [hpos] at hdrop2
              by_cases hj : j2 ≥ 1#usize
              · simp only [hj, ↓reduceIte]
                have hj1 : 1 ≤ j2.val := by scalar_tac
                refine spec_bind (row_site_agree hca d1 l) ?_
                intro o1 ⟨hn1, hs1'⟩
                have hfail : (∀ f D m, P.definitions[d1.val]? = some D → D.member l.val = some m →
                    m.expr.IsGiven → (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) → False) →
                    ∀ q, ¬ Run P (Evidence.ofPlan P A) P.root k q := fun hb =>
                  fail_label_bad hrun (rest := k.drop (i.val + 2)) (l := l.val) (j := j2.val)
                    (by rw [hdrop, hdrop2]) (fun f D m h1 h2 h3 h4 _ => hb f D m h1 h2 h3 h4)
                cases o1 with
                | none =>
                  simp only [spec_ok]
                  exact ⟨fun h => by simp at h, fun _ => hfail (hn1 rfl), by simp⟩
                | some f =>
                  obtain ⟨D, md, hDl, hmm, hgiv, hty⟩ := hs1' f rfl
                  step as ⟨i4, hi4⟩
                  have htk : k.take (i.val + 2) =
                      k.take i.val ++ [Segment.label l.val, Segment.position j2.val] := by
                    rw [List.take_add, hdrop, hdrop2]; simp
                  have hnew : Run P (Evidence.ofPlan P A) P.root (k.take i4.val) f.val := by
                    rw [hi4, htk]
                    exact hrun.append (Run.row hDl hmm hgiv hty hj1 (Run.nil _))
                  refine ⟨fun _ => ⟨by omega, hnew⟩, fun h => by simp at h, ?_⟩
                  simp only [↓reduceIte]
                  omega
              · simp only [hj, ↓reduceIte, spec_ok]
                refine ⟨fun h => by simp at h, fun _ => fail_label_bad hrun
                  (rest := k.drop (i.val + 2)) (l := l.val) (j := j2.val) ?_ ?_, by simp⟩
                · rw [hdrop, hdrop2]
                · intro f D m _ _ _ _ h1
                  apply hj
                  have : 1 ≤ j2.val := h1
                  scalar_tac
          · have hc2' : ¬ i2.val < segs.val.length := by
              intro h; apply hc2; simpa [alloc.vec.Vec.len] using h
            simp only [hc2, ↓reduceIte, Std.bind_ok]
            simp only [spec_ok]
            have hdn : k.drop (i.val + 1) = [] := by
              apply List.drop_of_length_le
              have := hs.length_eq; omega
            refine ⟨fun h => by simp at h, fun _ => fail_label_end hrun (rest := k.drop (i.val + 1))
              hdrop (fun j rest' h => by rw [hdn] at h; simp at h), by simp⟩
        | Application n =>
          have happ : k[i.val]'hik = Segment.application n.val := by
            revert hseg
            generalize k[i.val]'hik = g
            cases g <;> simp [SegRep, NatRep, WordRep]
            intro h _; exact h.symm
          have hdrop : k.drop i.val = Segment.application n.val :: k.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons hik, happ]
          simp only []
          refine spec_bind (applied_definition_agree _ d1 n hca.prog hca.tables hca.shaped
            hca.wf) ?_
          intro o ⟨hn, hsm⟩
          cases o with
          | none =>
            simp only [spec_ok]
            exact ⟨fun h => by simp at h, fun _ => fail_app_bad hrun (rest := k.drop (i.val + 1))
              hdrop (fun l f args h => hn rfl l _ h), by simp⟩
          | some f =>
            step as ⟨i2, hi2⟩
            obtain ⟨l, args, hev⟩ := hsm f rfl
            have htk : k.take (i.val + 1) = k.take i.val ++ [Segment.application n.val] := by
              rw [List.take_add, hdrop]; simp
            have hnew : Run P (Evidence.ofPlan P A) P.root (k.take i2.val) f.val := by
              rw [hi2, htk]
              exact hrun.append (Run.app hev (Run.nil _))
            refine ⟨fun _ => ⟨by omega, hnew⟩, fun h => by simp at h, ?_⟩
            simp only [↓reduceIte]
            omega
        | Position j =>
          have hpos : k[i.val]'hik = Segment.position j.val := by
            revert hseg
            generalize k[i.val]'hik = g
            cases g <;> simp [SegRep, NatRep, WordRep]
            intro h _; exact h.symm
          have hdrop : k.drop i.val = Segment.position j.val :: k.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons hik, hpos]
          simp only [spec_ok]
          exact ⟨fun h => by simp at h, fun _ => fail_position hrun hdrop, by simp⟩
      · simp only [hc, ↓reduceIte, spec_ok]
        have hlen : i.val = k.length := by
          have := hs.length_eq
          have : ¬ i.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hc
          omega
        exact ⟨fun h => by simp at h, fun _ => by rw [hlen] at hrun; simpa using hrun⟩
  · refine ⟨fun _ => ⟨by simp, ?_⟩, fun h => by simp at h⟩
    simpa [hd] using (Run.nil P.root : Run P (Evidence.ofPlan P A) P.root [] P.root)

/-- `Ctx::site`: the definition of the instance at a path, against the sites of the evidence. -/
theorem site_agree {nodes : List ir.program.Node} (self : eval.context.Ctx) (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) {P : Program} {A : Annotations}
    (hca : CtxAgree self P A) (hp : PathRep heap path.val k) :
    eval.context.Ctx.site self heap path ⦃ r =>
      (r = none → ∀ q, ¬ Site P (Evidence.ofPlan P A) k q) ∧
      (∀ d, r = some d → Site P (Evidence.ofPlan P A) k d.val) ⦄ := by
  unfold eval.context.Ctx.site
  refine spec_bind (path_segments_spec heap hw path k hp) ?_
  intro segs ⟨hs, _⟩
  have hroot : self.program.root.val = P.root := hca.prog.2.2.1.1
  refine spec_bind (site_loop_spec self.program.exprs self.program.definitions
    self.program.measures self.program.root self.annotations self.tables self.request segs
    (P := P) (A := A) hca k hs hroot) ?_
  rintro ⟨d, ok1⟩ ⟨hf, ht⟩
  cases ok1 with
  | false =>
    show (ok none : Result (Option Usize)) ⦃ _ ⦄
    simp only [spec_ok]
    exact ⟨fun _ q hq => hf rfl q (site_iff_run.mp hq), fun d h => by simp at h⟩
  | true =>
    show (ok (some d) : Result (Option Usize)) ⦃ _ ⦄
    simp only [spec_ok]
    exact ⟨fun h => by simp at h, fun d' h => by
      simp at h; subst h; exact site_iff_run.mpr (ht rfl)⟩

end Lemma.Link.Encode
