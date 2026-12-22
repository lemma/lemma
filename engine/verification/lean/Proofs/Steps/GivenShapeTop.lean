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

open F1

theorem gs_top_loop (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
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
    ∃ b, DimCall c.prog (fun buffer state =>
      eval.given.try_shape_list_loop buffer ctx.program ctx.annotations ctx.tables ctx.request
        known fr inst df lb ty e (alloc.vec.Vec.deref items) state ok1 i)
      b (ReqStepRoom (.list its)) ∧
      (b = true ↔ E.NoInstance ∧ ∀ y ∈ its, Shape c I.definition l (.elem E) y) := by
  have hlen : (ids items).length = its.length := hits.length_eq
  have hlen' : (ids items).length = items.val.length := by simp [ids]
  by_cases h1 : ok1 = true
  · have hall := hok.mp h1
    by_cases h2 : i.val < items.val.length
    · have h3 : i < Slice.len (alloc.vec.Vec.deref items) := by
        simp [Slice.len,deref_val]; scalar_tac
      obtain ⟨u, hu⟩ : ∃ u, items.val[i.val]? = some u := ⟨_, List.getElem?_eq_getElem h2⟩
      have hids : (ids items)[i.val]? = some u.val := by simp [ids, hu]
      obtain ⟨y, hy, hry⟩ : ∃ y, its[i.val]? = some y ∧
          ReqValRep ctx.request.values.val heap u.val y := by
        have := given_forall₂_getElem? hits i.val
        rw [hids] at this
        cases hq : its[i.val]? with
        | none => rw [hq] at this; exact absurd this (by simp)
        | some y => rw [hq] at this; exact ⟨y, rfl, this⟩
      obtain ⟨rvR, hrvR⟩ := Lemma.Machine.reqValRep_node hry
      have index := HeapSpec.slice_index_ok (v := alloc.vec.Vec.deref items) (u := i) (x := u)
        (by rw [deref_val]; exact hu)
      obtain ⟨b2, hb2, hi2⟩ := gs_shape_elem hSizeRow hUnitRank hMemberRank hE
        ⟨fr, inst, df, lb, ty⟩ e I l E hdef hlab hm hEl u.val rvR y hry hrvR
        (hcs y (List.mem_iff_getElem?.mpr ⟨i.val, hy⟩))
        hK (hsub y (List.mem_iff_getElem?.mpr ⟨i.val, hy⟩))
      obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, i + 1#usize = ok i3 ∧ i3.val = i.val + 1 := by
        obtain ⟨i3, hi3, hv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        exact ⟨i3, hi3, by simpa using hv⟩
      have step : b2 = true ↔ E.NoInstance ∧ ∀ k y, k < i3.val → its[k]? = some y →
          Shape c I.definition l (.elem E) y := by
        rw [hi2, hi3v]
        constructor
        · intro h
          refine ⟨hall.1, fun k z hk hkz => ?_⟩
          by_cases hkj : k = i.val
          · subst hkj
            rw [hy] at hkz
            cases hkz
            exact h
          · exact hall.2 k z (by omega) hkz
        · intro h
          exact h.2 i.val y (by omega) hy
      obtain ⟨r,tail,post⟩ := gs_top_loop hSizeRow hUnitRank hMemberRank hE fr inst df lb
        ty e I l E hdef hlab hm hEl items its hits hcs hK hsub b2 i3 (by omega) step
      have call := hb2.restrict (guard := ReqStepRoom (.list its))
        (fun room => room.sub (.single (by simpa [ReqVal.parts] using List.mem_of_getElem? hy)))
      refine ⟨r,call.thenCall tail ?_ ?_,post⟩
      · intro M buffer state next read
        unfold eval.given.try_shape_list_loop
        rw [loop.eq_def]
        simp only [eval.given.try_shape_list_loop.body,h1,h3,↓reduceIte,index,bind_ok,HeapSpec.vec_index_ok hrvR]
        simp [
          read,hi3,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M buffer state reason next read
        unfold eval.given.try_shape_list_loop
        rw [loop.eq_def]
        simp only [eval.given.try_shape_list_loop.body,h1,h3,↓reduceIte,index,bind_ok,HeapSpec.vec_index_ok hrvR]
        simp [
          read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · have h3 : ¬ i < Slice.len (alloc.vec.Vec.deref items) := by
        simp [Slice.len,deref_val]; omega
      refine ⟨true, .constant true ?_, ?_⟩
      · intros
        unfold eval.given.try_shape_list_loop
        rw [loop.eq_def]
        simp [eval.given.try_shape_list_loop.body,h1,h3]
      · refine ⟨fun _ => ⟨hall.1, fun y hy => ?_⟩,fun _ => rfl⟩
        obtain ⟨k, hky⟩ := List.mem_iff_getElem?.mp hy
        exact hall.2 k y (by have := (List.getElem?_eq_some_iff.mp hky).1; omega) hky
  · refine ⟨false,.constant false ?_,?_⟩
    · intros
      unfold eval.given.try_shape_list_loop
      rw [loop.eq_def]
      simp [eval.given.try_shape_list_loop.body,h1]
    · simp only [Bool.false_eq_true,false_iff]
      intro h
      exact h1 (hok.mpr ⟨h.1, fun k y _ hky => h.2 y (List.mem_iff_getElem?.mpr ⟨k, hky⟩)⟩)
termination_by items.val.length - i.val
decreasing_by omega

theorem gs_shape_top (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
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
    ∃ b, DimCall c.prog (fun inst state =>
      eval.given.try_shape_top inst ctx known s rvR state) b (ReqStepRoom rv) ∧
      (b = true ↔ Shape c I.definition l T rv) := by
  have hinv := gs_reqValRep_inv hrv hid
  cases hty : s.ty with
  | Elem e =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    rename_i E
    obtain ⟨b, hb, hiff⟩ := gs_shape_elem hSizeRow hUnitRank hMemberRank hE s e I l E hdef
      hlab hm hT i rvR rv hrv hid hnamed hK (fun _ hk => namesPath_of_itemPaths hk)
    exact ⟨b, by simpa only [eval.given.try_shape_top, hty] using hb, hiff⟩
  | List e =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    rename_i E
    rcases hinv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, hw, hq⟩ | ⟨ps, v, rfl, rfl, hp⟩ |
      ⟨n, fs, r, v, rfl, rfl, hw, hq, hf⟩ | ⟨n, u, r, ru, rfl, rfl, hw, hq, hu⟩ |
      ⟨x, y, a, b, rfl, rfl, hx, hy⟩ | ⟨items, v, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, hn⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
    · obtain ⟨bn, hbn, hbniff⟩ := gs_no_instance e E hT
      obtain ⟨b, hb, hiff⟩ := gs_top_loop hSizeRow hUnitRank hMemberRank
        hE s.frame s.instance s.definition s.label s.ty e I l E hdef hlab hm hT v items hi
        (fun y hy => by cases hnamed with | list hi' => exact hi' y hy)
        hK (fun y hy k hk => by
          show k ∈ (ReqVal.list items).pathsRead
          simp only [ReqVal.pathsRead, List.mem_flatMap]
          exact ⟨y, hy, hk⟩)
        bn 0#usize
        (by simp) (by simp [hbniff])
      refine ⟨b, ?_, ?_⟩
      · simpa only [eval.given.try_shape_top, hty, eval.given.try_shape_list, bind_ok, hbn] using hb
      · rw [hiff, gs_shape_list]
        constructor
        · rintro ⟨h1, h2⟩; exact .inl ⟨_, rfl, h1, h2⟩
        · rintro (⟨its, h, h1, h2⟩ | ⟨-, n, h⟩ | ⟨-, n, h⟩)
          · cases h; exact ⟨h1, h2⟩
          · cases h
          · cases h
    · -- rows
      cases e <;> cases E <;> try (exfalso; exact hT)
      · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
      · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
      · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
      · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
      · exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
      · rename_i ds dds
        refine ⟨decide (alloc.vec.Vec.len ds = 1#usize), .constant (decide (alloc.vec.Vec.len ds = 1#usize)) (by intros; simp [eval.given.try_shape_top, hty]), ?_⟩
        have hl : alloc.vec.Vec.len ds = 1#usize ↔ ds.length = 1 := by
          constructor
          · intro h; simpa using congrArg UScalar.val h
          · intro h; exact UScalar.val_eq_imp _ _ (by simpa using h)
        rw [decide_eq_true_eq, hl, gs_setRep_one hT, gs_shape_list]
        simp
      · exact ⟨true, .constant (true) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_list]⟩
  | Keyed ds ps =>
    rw [hty] at hT
    cases T <;> try (exfalso; exact hT)
    exact ⟨false, .constant (false) (by intros; simp [eval.given.try_shape_top, hty]), by simp [gs_shape_keyed]⟩

theorem gvShapeTop_proof (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) : GvShapeTop := by
  intro ctx heap c memo es known F s id rvR Φ I l T rv hE hm hSup hid hrv hnamed hK
  obtain ⟨-, -, -, hdef, hlab, hT⟩ := hSup
  obtain ⟨b,call,result⟩ := gs_shape_top hSizeRow hUnitRank hMemberRank hE s I l T hdef.1 hlab.1 hm hT
    id.val rvR rv hrv hid hnamed hK
  refine ⟨b,?_,result⟩
  simp [eval.given.shape_top,call.direct,eval.given.direct_shape,uncurry]

end Lemma.Link
