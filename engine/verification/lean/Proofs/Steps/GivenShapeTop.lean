module
public import Proofs.Steps.GivenShapeElem

/-! `shape_top` decides `Shape` for the type of the member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_no_instance (e : ir.syntax.Elem) (E : Elem) (h : ElemRep e E) :
    ∃ b, eval.given.no_instance e = ok b ∧ (b = true ↔ E.NoInstance) := by
  cases e <;> cases E <;> try (exfalso; exact h)
  · exact ⟨true, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨true, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨true, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨true, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨true, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨false, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩
  · exact ⟨false, by simp [eval.given.no_instance], by simp [Elem.NoInstance]⟩

/-- A set of one definition: the `Vec` has one element. -/
theorem gs_setRep_one {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    (v.length = 1) ↔ ∃ dd, s = {dd} := by
  obtain ⟨hs, -, rfl⟩ := h
  have hnd : (ids v).Nodup := hs.imp (fun h => ne_of_lt h)
  have hl : (ids v).length = v.val.length := by simp [ids]
  constructor
  · intro h1
    have : (ids v).length = 1 := by rw [hl]; exact h1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp this
    exact ⟨x, by rw [hx]; rfl⟩
  · rintro ⟨dd, hdd⟩
    have := List.toFinset_card_of_nodup hnd
    rw [hdd] at this
    simp at this
    show v.val.length = 1
    omega

theorem gs_top_loop (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (fr inst df lb : Usize) (ty : ir.syntax.Ty) (e : ir.syntax.Elem) (I : Instance) (l : Nat)
    (E : Elem)
    (hdef : df.val = I.definition) (hlab : lb.val = l)
    (hm : ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member l = some m)
    (hEl : ElemRep e E) (items : alloc.vec.Vec Usize) (its : List ReqVal)
    (hits : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) its)
    (hcs : ∀ y ∈ its, y.Named)
    {known : eval.given.KnownPaths} {F : Prop} {rv0 : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv0)
    (hsub : ∀ y ∈ its, ∀ k ∈ itemPaths y, rv0.NamesPath k)
    (ok1 : Bool) (i : Usize) (hi : i.val ≤ items.val.length)
    (hok : ok1 = true ↔ E.NoInstance ∧ ∀ k y, k < i.val → its[k]? = some y →
      Shape c I.definition l (.elem E) y) :
    eval.given.shape_top_loop ctx.program ctx.annotations ctx.tables ctx.request known fr inst df lb ty e items ok1 i
      ⦃ b => b = true ↔ E.NoInstance ∧ ∀ y ∈ its, Shape c I.definition l (.elem E) y ⦄ := by
  have hlen : (ids items).length = its.length := hits.length_eq
  have hlen' : (ids items).length = items.val.length := by simp [ids]
  unfold eval.given.shape_top_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ items.val.length ∧
      (q.1 = true ↔ E.NoInstance ∧ ∀ k y, k < q.2.val → its[k]? = some y →
        Shape c I.definition l (.elem E) y))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold eval.given.shape_top_loop.body
    by_cases h1 : o = true
    · simp only [h1, ↓reduceIte]
      have hall := ho.mp h1
      by_cases h2 : j.val < items.val.length
      · have h3 : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
        simp only [h3, ↓reduceIte]
        obtain ⟨u, hu⟩ : ∃ u, items.val[j.val]? = some u := ⟨_, List.getElem?_eq_getElem h2⟩
        have hids : (ids items)[j.val]? = some u.val := by simp [ids, hu]
        obtain ⟨y, hy, hry⟩ : ∃ y, its[j.val]? = some y ∧
            ReqValRep ctx.request.values.val heap u.val y := by
          have := given_forall₂_getElem? hits j.val
          rw [hids] at this
          cases hq : its[j.val]? with
          | none => rw [hq] at this; exact absurd this (by simp)
          | some y => rw [hq] at this; exact ⟨y, rfl, this⟩
        obtain ⟨rvR, hrvR⟩ := Lemma.Machine.reqValRep_node hry
        rw [Lemma.Link.HeapSpec.vec_index_ok hu]
        simp only [bind_ok]
        rw [Lemma.Link.HeapSpec.vec_index_ok hrvR]
        simp only [bind_ok]
        obtain ⟨b2, hb2, hi2⟩ := gs_shape_elem hSizeRow hUnitRank hMemberRank hFD hE
          ⟨fr, inst, df, lb, ty⟩ e I l E hdef hlab hm hEl u.val rvR y hry hrvR
          (hcs y (List.mem_iff_getElem?.mpr ⟨j.val, hy⟩))
          hK (hsub y (List.mem_iff_getElem?.mpr ⟨j.val, hy⟩))
        rw [hb2]
        simp only [bind_ok]
        obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, j + 1#usize = ok i3 ∧ i3.val = j.val + 1 := by
          obtain ⟨i3, hi3, hv⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
            (by scalar_tac))
          exact ⟨i3, hi3, by simpa using hv⟩
        rw [hi3]
        simp only [bind_ok]
        refine (spec_ok _).mpr ?_
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi2, hi3v]
        constructor
        · intro h
          refine ⟨hall.1, fun k z hk hkz => ?_⟩
          by_cases hkj : k = j.val
          · subst hkj
            rw [hy] at hkz
            cases hkz
            exact h
          · exact hall.2 k z (by omega) hkz
        · intro h
          exact h.2 j.val y (by omega) hy
      · have hjl : j.val = items.val.length := by omega
        have h3 : ¬ j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; omega
        simp only [h3, ↓reduceIte, spec_ok, true_iff]
        refine ⟨hall.1, fun y hy => ?_⟩
        obtain ⟨k, hky⟩ := List.mem_iff_getElem?.mp hy
        exact hall.2 k y (by have := (List.getElem?_eq_some_iff.mp hky).1; omega) hky
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        exfalso
        apply h1
        rw [ho]
        exact ⟨h.1, fun k y _ hky => h.2 y (List.mem_iff_getElem?.mpr ⟨k, hky⟩)⟩
  · exact ⟨hi, hok⟩

theorem gs_shape_top (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (I : Instance) (l : Nat) (T : Ty)
    (hdef : s.definition.val = I.definition) (hlab : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member l = some m)
    (hT : TyRep s.ty T) (i : Nat) (rvR : eval.request.ReqVal) (rv : ReqVal)
    (hrv : ReqValRep ctx.request.values.val heap i rv)
    (hid : ctx.request.values.val[i]? = some rvR) (hnamed : rv.Named)
    {known : eval.given.KnownPaths} {F : Prop}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv) :
    ∃ b, eval.given.shape_top ctx known s rvR = .ok b ∧
      (b = true ↔ Shape c I.definition l T rv) := by
  have hinv := gs_reqValRep_inv hrv hid
  cases hty : s.ty with
  | Elem e =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    rename_i E
    obtain ⟨b, hb, hiff⟩ := gs_shape_elem hSizeRow hUnitRank hMemberRank hFD hE s e I l E hdef
      hlab hm hT i rvR rv hrv hid hnamed hK (fun _ hk => namesPath_of_itemPaths hk)
    exact ⟨b, by simp [eval.given.shape_top, hty, hb], hiff⟩
  | List e =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    rename_i E
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
    · obtain ⟨bn, hbn, hbniff⟩ := gs_no_instance e E hT
      obtain ⟨b, hb, hiff⟩ := spec_imp_exists (gs_top_loop hSizeRow hUnitRank hMemberRank hFD
        hE s.frame s.instance s.definition s.label s.ty e I l E hdef hlab hm hT v items hi
        (fun y hy => by cases hnamed with | list hi' => exact hi' y hy)
        hK (fun y hy k hk => by
          show k ∈ (ReqVal.list items).pathsRead
          simp only [ReqVal.pathsRead, List.mem_flatMap]
          exact ⟨y, hy, hk⟩)
        bn 0#usize
        (by simp) (by simp [hbniff]))
      refine ⟨b, ?_, ?_⟩
      · simp only [eval.given.shape_top, hty, bind_ok, hbn]
        rw [hty] at hb
        exact hb
      · rw [hiff, gs_shape_list]
        constructor
        · rintro ⟨h1, h2⟩; exact .inl ⟨_, rfl, h1, h2⟩
        · rintro (⟨its, h, h1, h2⟩ | ⟨-, n, h⟩ | ⟨-, n, h⟩)
          · cases h; exact ⟨h1, h2⟩
          · cases h
          · cases h
    · -- rows
      cases e <;> cases E <;> try (exfalso; exact hT)
      · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
      · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
      · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
      · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
      · exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
      · rename_i ds dds
        refine ⟨decide (alloc.vec.Vec.len ds = 1#usize), by simp [eval.given.shape_top, hty], ?_⟩
        have hl : alloc.vec.Vec.len ds = 1#usize ↔ ds.length = 1 := by
          constructor
          · intro h; simpa using congrArg UScalar.val h
          · intro h; exact UScalar.val_eq_imp _ _ (by simpa using h)
        rw [decide_eq_true_eq, hl, gs_setRep_one hT, gs_shape_list]
        simp
      · exact ⟨true, by simp [eval.given.shape_top, hty], by simp [gs_shape_list]⟩
  | Keyed ds ps =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    exact ⟨false, by simp [eval.given.shape_top, hty], by simp [gs_shape_keyed]⟩

theorem gvShapeTop_proof (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim) : GvShapeTop := by
  intro ctx heap c memo es known F s id rvR Φ I l T rv hE hm hSup hid hrv hnamed hK
  obtain ⟨-, -, -, hdef, hlab, hT⟩ := hSup
  exact gs_shape_top hSizeRow hUnitRank hMemberRank hFD hE s I l T hdef.1 hlab.1 hm hT
    id.val rvR rv hrv hid hnamed hK

end Lemma.Link
