module
public import Proofs.Query.RustMustForm
public import Proofs.Apply.Cells
public import Proofs.Query.RustCanonPath

/-! Part C10b of goal 5, run 2: **`Musts::form_set`**, case by case (RustMustForm.lean). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record Lemma.Link.QueryCanon Lemma.Link.Apply

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

theorem memberOf_some {I : Instance} {l : Nat} {md : MemberDecl} (h : memberOf? w I l = some md) :
    ∃ D, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some md := by
  unfold memberOf? at h
  cases hD : w.ctx.prog.definitions[I.definition]? with
  | none => simp [hD] at h
  | some D =>
    simp only [hD, Option.bind_some] at h
    exact ⟨D, rfl, h⟩

theorem formSet_name_none {Φ : Frame} {l : Nat} (h : memberOf? w Φ.instance l = none) :
    formSet w (mustSet w A) Φ (.name l) = ∅ := by
  unfold memberOf? at h
  simp only [formSet]
  cases hD : w.ctx.prog.definitions[Φ.instance.definition]? with
  | none => rfl
  | some D =>
    simp only [hD, Option.bind_some] at h
    simp [h]

theorem interUpTo_all (S : Place → Set Key) (Φ : Frame) (E : List Expr) :
    interUpTo S Φ E E.length = {k | ∀ p ∈ E, k ∈ S ⟨Φ, p⟩} := by
  ext k
  simp only [interUpTo, Set.mem_ofPred_eq]
  constructor
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact h i hi _ (List.getElem?_eq_getElem hi)
  · intro h i _ e he
    exact h e (List.mem_of_getElem? he)

/-- The singleton of a key, of one path id. -/
theorem kSet_single {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {i : Nat} {k : Key}
    (hs : IdSetRep s [i]) (hk : PathRep heap i k) : KSet heap (.Keys s) {k} := by
  refine ⟨[i], hs, fun j hj => ⟨k, by rw [List.mem_singleton.mp hj]; exact hk⟩, fun k' => ?_⟩
  simp only [Set.mem_singleton_iff, List.mem_singleton, exists_eq_left]
  constructor
  · rintro rfl
    exact hk
  · intro h
    exact (pathRep_fun hk h).symm

theorem chooseP_needs {Φ : Frame} {d : Expr} {bl : List (Expr × Expr)} {ty : Ty} {σ : Place}
    (h : ChooseP Φ d bl σ) : MustNeeds w ⟨Φ, .choose d bl ty⟩ σ := by
  rcases h with rfl | ⟨cv, hcv, rfl | rfl⟩
  · exact .choose (Or.inl rfl)
  · exact .choose (Or.inr ⟨cv, hcv, Or.inl rfl⟩)
  · exact .choose (Or.inr ⟨cv, hcv, Or.inr rfl⟩)

/-- **`Musts::form_set`** of a place whose needs are asked for: `formSet` of the place, or the
canonical place (not computed) of a place it needs, with the others of a projection on `wanted`. -/
theorem form_set_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hg : Grows g) (hc : WCtx nodes ctx w)
    (hR : RecallFSpec nodes w false g)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + 2 * formB gE g D π.expr (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.form_set ms W heap p wanted ⦃
      FPost nodes ctx w A G (formB gE g D π.expr (wl W heap ps T)) ms W heap ps T π wanted ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp
  dsimp only at hΦ hx hAsk hroom ⊢
  have hF := grows_mF hgE hg D
  have hx0 : wl W heap ps T ≤ formB gE g D x (wl W heap ps T) := (grows_formB hgE hg D x).2 _
  have hP : projB gE g D (wl W heap ps T) ≤ formB gE g D x (wl W heap ps T) := by
    unfold formB
    omega
  have hI : (mF gE g D)^[1 + 2 * formLen x] (wl W heap ps T) ≤
      formB gE g D x (wl W heap ps T) := by
    unfold formB
    omega
  have h1 : mF gE g D (wl W heap ps T) ≤ formB gE g D x (wl W heap ps T) :=
    le_trans (iterate_le_iterate hF (show 1 ≤ 1 + 2 * formLen x by omega) _) hI
  have hcx : canF gE D (wl W heap ps T + 2) ≤ formB gE g D x (wl W heap ps T) :=
    (canF2_le_mF D _).trans h1
  have hcx0 : canF gE D (wl W heap ps T) ≤ formB gE g D x (wl W heap ps T) :=
    (canF_le_mF hgE D _).trans h1
  have hcells : heap.cells.val.length + ps.length + 2 ≤ wl W heap ps T := cells_le_wl W heap ps T
  have hcanF := grows_canF hgE D
  have hc2 : wl W heap ps T + 2 ≤ canF gE D (wl W heap ps T + 2) := hcanF.2 _
  unfold eval.query.machine.Musts.form_set
  refine spec_bind (gv_frame_instance hΦ) ?_
  intro inst hinst
  rw [hM.hctx]
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  have hn' : ctx.program.exprs.nodes.val[p.expr.val]? = some n := by rw [← hc.nodes]; exact hn
  rw [vec_index_ok hn', bind_ok]
  cases hx with
  | boolean h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | number h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | text h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | self h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | apply h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | unit h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | prim h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | range h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | lower h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | upper h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | member h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | list h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | append h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | map h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | filter h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | sort h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | find h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | any h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | all h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | sum h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | product h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | top h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | first h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | last h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | unique h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | index h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | lookup h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | sizeOf h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none hM hms hx0 (by simp [formSet])
  | @givenNone _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨Tk, hTk, htr⟩ := ho
      rw [hl.1] at hTk
      exact fpost_pending hwe hens hcan hM hms htr
        (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hTk], .bound hTk⟩)
        (fun v h => by subst h; simp [formSet, hTk]) hAsk hx0 hcx0 (by omega)
    | none =>
      rw [hl.1] at ho
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (has_zero_spec heap hM.wf path _ hpath) ?_
      intro b1 hb1
      subst hb1
      by_cases hz : Segment.position 0 ∈ Φ.instance.path
      · simp only [hz, decide_true, ↓reduceIte]
        exact fpost_none hM hms hx0 (by simp [formSet, ho, hz])
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine spec_bind idSet_new_spec ?_
        intro s hs
        obtain ⟨i, heap1, hpp, hstep, hpr⟩ := path_push_step (s := .Label u) (g := .label l) hwe
          hM.wf (by omega) hpath hl
        rw [hpp, bind_ok]
        have hsm := path_push_small hM.wf (by omega) hpath hpp hM.small
        obtain ⟨hst1, hwl1⟩ := heap_mstep hM hstep hsm
        refine spec_bind (idSet_insert_spec hs i (by simp; omega)) ?_
        rintro ⟨bb, s1⟩ ⟨-, hs1⟩
        simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hs1
        show (ok (core.result.Result.Ok (eval.query.machine.KeySet.Keys s1), W, heap1, wanted) :
          Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨ps, T, hst1, mustsRep_mono hst1.ext hst1.pre hms,
          by show wl W heap1 ps T ≤ _; omega, fun s' hs' => ?_,
          fun y hy => by cases hy⟩
        cases hs'
        refine ⟨rfl, ?_⟩
        have hS : formSet w (mustSet w A) Φ (.given l none) = {Φ.keyOf l} := by
          simp [formSet, ho, hz]
        rw [hS]
        exact kSet_single hs1 hpr
  | @givenSome _ u j l e h hl he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨Tk, hTk, htr⟩ := ho
      rw [hl.1] at hTk
      exact fpost_pending hwe hens hcan hM hms htr
        (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hTk], .bound hTk⟩)
        (fun v h => by subst h; simp [formSet, hTk]) hAsk hx0 hcx0 (by omega)
    | none =>
      rw [hl.1] at ho
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact fpost_none hM hms hx0 (by simp [formSet, ho])
  | @«name» _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_definition hinst) ?_
    intro d hd
    refine spec_bind (given_member hc.agree.prog hc.agree.tables d u) ?_
    intro o ho
    have ho' := member_of_post hc hd hl ho
    cases hm : memberOf? w Φ.instance l with
    | none =>
      rw [hm] at ho'
      subst ho'
      exact fpost_none hM hms hx0 (formSet_name_none hm)
    | some md =>
      rw [hm] at ho'
      obtain ⟨m, rfl, hmr⟩ := ho'
      obtain ⟨DD, hD, hmd⟩ := memberOf_some hm
      dsimp only
      refine spec_bind (member_place_mstep hwe hM hinst hl hmr.2.2.2 (by omega)) ?_
      rintro ⟨q, heap1⟩ ⟨hst1, hwl1, hq⟩
      dsimp only at hst1 hwl1 hq
      exact fpost_get_run hwe hens hcan hst1 (mustsRep_mono hst1.ext hst1.pre hms) hq
        (.name hD hmd) (by simp [formSet, hD, hmd]) hAsk (((grows_canF hgE D).1 hwl1).trans hcx)
        (by omega)
  | @binder _ u k h hk =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hpl : Φ.positions.length = Φ.binders.length := by
      simp [Frame.positions, Frame.binders]
    refine spec_bind (frame_positions_spec hM.wf (by omega) hΦ) ?_
    intro positions hpos
    have hpl' : positions.val.length = Φ.positions.length := hpos.length_eq
    by_cases hbk : k < Φ.binders.length
    · obtain ⟨t, ht, xt, hxt, htr⟩ := s1_frame_binder_some heap hM.wf hΦ u (by rw [hk.1]; exact hbk)
      rw [ht, bind_ok]
      rw [hk.1] at hxt
      have hlt : u < alloc.vec.Vec.len positions := by
        have : u.val < positions.val.length := by rw [hk.1]; omega
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i2, pk, hi2, hpk, hi2r⟩ := forall₂_getElem?_both hpos (i := u.val) (by rw [hk.1]; omega)
      rw [hk.1] at hi2 hpk
      rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions u) =
        ok i2 from vec_index_ok (by rw [hk.1]; exact hi2), bind_ok]
      by_cases hz : pk = 0
      · have hi2z : (i2 != 0#usize) = false := by
          have : i2.val = 0 := by rw [hi2r.1, hz]
          simp
          scalar_tac
        rw [hi2z]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine fpost_none hM hms hx0 ?_
        cases xt with
        | ready v' => simp [formSet, hxt]
        | pending y Φ' => simp [formSet, hxt, hpk, hz]
      · have hi2z : (i2 != 0#usize) = true := by
          have : i2.val ≠ 0 := by rw [hi2r.1]; exact hz
          simp [bne_iff_ne, ne_eq]
          intro h0
          apply this
          rw [h0]
        rw [hi2z]
        simp only [↓reduceIte]
        have hp0 : Φ.positions[k]? ≠ some 0 := by rw [hpk]; simpa using hz
        exact fpost_pending hwe hens hcan hM hms htr
          (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hxt, hp0], .binder hxt hp0⟩)
          (fun v' h => by subst h; simp [formSet, hxt]) hAsk hx0 hcx0 (by omega)
    · have hnone : Φ.binders[k]? = none := List.getElem?_eq_none (by omega)
      rw [s1_frame_binder_none heap hM.wf hΦ u (by rw [hk.1]; exact hnone), bind_ok]
      exact fpost_none hM hms hx0 (by simp [formSet, hnone])
  | project h he hl hs ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_mono (project_set_spec hwe hgE hg hc hR hens hcan hM hms hΦ he hl hAsk
      (by omega)) ?_
    rintro r ⟨ps', T', a1, a2, a3, a4, a5⟩
    refine ⟨ps', T', a1, a2, a3.trans hP, a4, fun y hy => ?_⟩
    obtain ⟨g1, ex, h1, h2, h3⟩ := a5 y hy
    exact ⟨g1, ex, h1, h2.trans hP, h3⟩
  | @and _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      exact fpost_none hM hms hx0 (by simp [formSet, hes])
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hI1 : (canF gE D)^[es.length] (wl W heap ps T) ≤ formB gE g D (.and es) (wl W heap ps T) :=
        (iterate_le_of_le hF (canF_le_mF hgE D) _ _).trans
          ((iterate_le_iterate hF (show es.length ≤ 1 + 2 * formLen (.and es) by
            simp [formLen]; omega) _).trans hI)
      refine spec_bind (inter_of_spec (es := alloc.vec.Vec.deref v) (E := es) hwe hgE hens hM hms hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)
        (fun T' h1 h2 e he' => hAsk T' h1 h2 _ (.and he')) hcan (by omega)) ?_
      rintro ⟨r, W1, heap1⟩ ⟨ps1, T1, hst1, hms1, hwl1, hok, herr⟩
      dsimp only at hst1 hms1 hwl1 hok herr
      show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨ps1, T1, hst1, hms1, hwl1.trans hI1, fun s' hs' => ⟨rfl, ?_⟩,
        fun y hy => ⟨?_, [], by simp, by simp, fun z hz => nomatch hz⟩⟩
      · have hS : formSet w (mustSet w A) Φ (.and es) = interUpTo (mustSet w A) Φ es es.length := by
          rw [interUpTo_all]
          simp [formSet, hes]
        rw [hS]
        exact hok s' hs'
      · refine getErr_imp (fun σ h => ?_) (herr y hy)
        obtain ⟨e', he', rfl⟩ := h
        exact .and he'
  | @or _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      exact fpost_none hM hms hx0 (by simp [formSet, hes])
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hI1 : (canF gE D)^[es.length] (wl W heap ps T) ≤ formB gE g D (.or es) (wl W heap ps T) :=
        (iterate_le_of_le hF (canF_le_mF hgE D) _ _).trans
          ((iterate_le_iterate hF (show es.length ≤ 1 + 2 * formLen (.or es) by
            simp [formLen]; omega) _).trans hI)
      refine spec_bind (inter_of_spec (es := alloc.vec.Vec.deref v) (E := es) hwe hgE hens hM hms hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)
        (fun T' h1 h2 e he' => hAsk T' h1 h2 _ (.or he')) hcan (by omega)) ?_
      rintro ⟨r, W1, heap1⟩ ⟨ps1, T1, hst1, hms1, hwl1, hok, herr⟩
      dsimp only at hst1 hms1 hwl1 hok herr
      show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨ps1, T1, hst1, hms1, hwl1.trans hI1, fun s' hs' => ⟨rfl, ?_⟩,
        fun y hy => ⟨?_, [], by simp, by simp, fun z hz => nomatch hz⟩⟩
      · have hS : formSet w (mustSet w A) Φ (.or es) = interUpTo (mustSet w A) Φ es es.length := by
          rw [interUpTo_all]
          simp [formSet, hes]
        rw [hS]
        exact hok s' hs'
      · refine getErr_imp (fun σ h => ?_) (herr y hy)
        obtain ⟨e', he', rfl⟩ := h
        exact .or he'
  | @choose _ d bs t x bl ty h hd hb ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hbl := branchesRep_length hb
    have hI1 : (canF gE D)^[1 + 2 * bl.length] (wl W heap ps T) ≤
        formB gE g D (.choose x bl ty) (wl W heap ps T) :=
      (iterate_le_of_le hF (canF_le_mF hgE D) _ _).trans (by simpa [formLen] using hI)
    refine spec_bind (choose_set_spec hwe hgE hens hcan hM hms hΦ hd
      (by simpa [alloc.vec.Vec.deref] using hb)
      (fun T' h1 h2 σ hσ => hAsk T' h1 h2 σ (chooseP_needs hσ)) (by omega)) ?_
    rintro ⟨r, W1, heap1⟩ ⟨ps1, T1, hst1, hms1, hwl1, hok, herr⟩
    dsimp only at hst1 hms1 hwl1 hok herr
    show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps1, T1, hst1, hms1, hwl1.trans hI1, fun s' hs' => ⟨rfl, ?_⟩,
      fun y hy => ⟨getErr_imp (fun σ h => chooseP_needs h) (herr y hy), [], by simp, by simp,
        fun z hz => nomatch hz⟩⟩
    simp only [formSet]
    exact hok s' hs'
  | violate h hg' he ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    show (ok (core.result.Result.Ok eval.query.machine.KeySet.All, W, heap, wanted) :
      Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps, T, MStep.refl hM, hms, hx0, fun s hs => by cases hs; exact ⟨rfl, rfl⟩,
      fun y hy => by cases hy⟩

end Lemma.Link.QueryMust
