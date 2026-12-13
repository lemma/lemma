module
public import Proofs.Query.RustMustFormL
public import Proofs.Query.RustMustStepL
public import Proofs.Query.RustMustFormSet
public import Proofs.Query.RustCloseGivenL

/-! Route B, layer 6 (rd-run-19): **`Musts::form_set` in the ledger** (`form_set_specL`). A finished canonical record supplies
the held frame of a member read by a name or projection and the held key of an unbound given. -/

@[expose] public section

open Classical Lemma.Machine

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record Lemma.Link.QueryCanon Lemma.Link.Apply
  Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- **`Musts::form_set`** of a place whose needs are asked for: `formSet` of the place, or the
canonical place (not computed) of a place it needs, with the others of a projection on `wanted`. -/
theorem form_set_specL {Ask : List Key → Place → Prop}
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    (hheld : GivenHeld heap π) (hU : FormFrames nodes heap w π) {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + S Λ.P Λ.A Λ.N ≤ Usize.max) :
    eval.query.machine.Musts.form_set ms W heap p wanted ⦃ r => ∃ inst n,
      eval.cells.frame_instance heap p.frame = ok inst ∧ nodes[p.expr.val]? = some n ∧
      FPostL nodes Λ ctx w A G ms W heap ps T p.frame inst n π wanted r ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp
  dsimp only at hΦ hx hAsk hroom hU ⊢
  obtain ⟨hcells, hR18⟩ := hM.small_le
  unfold eval.query.machine.Musts.form_set
  refine spec_bind (with_call (gv_frame_instance hΦ)) ?_
  rintro inst ⟨frame,hinst⟩
  rw [hM.hctx]
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  have hn' : ctx.program.exprs.nodes.val[p.expr.val]? = some n := by rw [← hc.nodes]; exact hn
  rw [vec_index_ok hn', bind_ok]
  refine spec_mono (P₀ := FPostL nodes Λ ctx w A G ms W heap ps T p.frame inst n ⟨Φ,x⟩ wanted)
    ?_ (fun _ post => ⟨inst,n,frame,hn,post⟩)
  cases hx with
  | boolean h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | number h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | text h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | self h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | apply h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | unit h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | prim h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | range h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | lower h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | upper h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | member h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | list h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | append h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | map h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | filter h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | sort h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | find h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | any h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | all h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | sum h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | product h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | top h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | first h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | last h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | unique h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | index h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | lookup h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | sizeOf h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_noneL hM hms (.plain trivial) (by simp [formSet])
  | @givenNone _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (with_call (gv_instance_argument hinst u)) ?_
    rintro o ⟨arg,ho⟩
    cases o with
    | some t =>
      obtain ⟨Tk, hTk, htr⟩ := ho
      rw [hl.1] at hTk
      exact fpost_pendingL hwe hens hcan cache hM hms (.argument arg) htr
        (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hTk], .bound hTk⟩)
        (fun v h => by subst h; simp [formSet, hTk]) hAsk
    | none =>
      rw [hl.1] at ho
      refine spec_bind (with_call (gv_instance_path hinst)) ?_
      rintro path ⟨key,hpath⟩
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (with_call (has_zero_spec heap hM.wf path _ hpath)) ?_
      rintro b1 ⟨zero,hb1⟩
      subst hb1
      by_cases hz : Segment.position 0 ∈ Φ.instance.path
      · simp only [hz, decide_true, ↓reduceIte]
        exact fpost_noneL hM hms (.zero arg key (by simpa [hz] using zero)) (by simp [formSet, ho, hz])
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (with_call idSet_new_spec) ?_
        rintro s ⟨new,hs⟩
        obtain ⟨i, heap1, hpp, hpr, hst1⟩ := QueryClose.path_push_heldL hwe hM hpath
          (s := .Label u) (g := .label l) hl (hheld l none rfl ho).2
        rw [hpp, bind_ok]
        have hc1 := hst1.stateL.small_le.1
        refine spec_bind (with_call (idSet_insert_spec hs i (by simp; omega))) ?_
        rintro ⟨bb, s1⟩ ⟨insert,-, hs1⟩
        simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hs1
        show (ok (core.result.Result.Ok (eval.query.machine.KeySet.Keys s1), W, heap1, wanted) :
          Result _) ⦃ _ ⦄
        rw [spec_ok]
        have keep := GlobalBytes.retainSet hM.ok.h64 (setRoom_of_count hs1 (by simp))
          (GlobalBytes.Built.more (GlobalBytes.builtNew new) (GlobalBytes.single insert))
        refine ⟨fun _ => .given arg key (by simpa [hz] using zero) new
          (GlobalBytes.pathStore hpp (closeCells hst1.stateL)) insert keep,ps, T, ⟨hst1, (PrivateKeep.refl W heap).extend hst1.ext⟩, mustsRep_mono hst1.ext hst1.pre hms,
          fun s' hs' => ?_,
          fun y hy => by cases hy⟩
        cases hs'
        refine ⟨rfl, ?_⟩
        have hS : formSet w (mustSet w A) Φ (.given l none) = {Φ.keyOf l} := by
          simp [formSet, ho, hz]
        rw [hS]
        exact kSet_single hs1 hpr
  | @givenSome _ u j l e h hl he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (with_call (gv_instance_argument hinst u)) ?_
    rintro o ⟨arg,ho⟩
    cases o with
    | some t =>
      obtain ⟨Tk, hTk, htr⟩ := ho
      rw [hl.1] at hTk
      exact fpost_pendingL hwe hens hcan cache hM hms (.argument arg) htr
        (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hTk], .bound hTk⟩)
        (fun v h => by subst h; simp [formSet, hTk]) hAsk
    | none =>
      rw [hl.1] at ho
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact fpost_noneL hM hms (.fallback arg) (by simp [formSet, ho])
  | @«name» _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (with_call (gv_instance_definition hinst)) ?_
    rintro d ⟨defn,hd⟩
    refine spec_bind (with_call (given_member hc.agree.prog hc.agree.tables d u)) ?_
    rintro o ⟨member,ho⟩
    rw [← hM.hctx] at member
    have ho' := member_of_post hc hd hl ho
    cases hm : memberOf? w Φ.instance l with
    | none =>
      rw [hm] at ho'
      subst ho'
      exact fpost_noneL hM hms (.absent defn member) (formSet_name_none hm)
    | some md =>
      rw [hm] at ho'
      obtain ⟨m, rfl, hmr⟩ := ho'
      obtain ⟨DD, hD, hmd⟩ := memberOf_some hm
      dsimp only
      refine spec_bind (with_call (member_place_mstepL hwe hM hinst hl hmr.2.2.2 (hU ⟨Φ.instance.frame l, md.expr⟩ (.name (by simp [memberPlace?, hm]))))) ?_
      rintro ⟨q, heap1⟩ ⟨place,hst1, hq,paid⟩
      dsimp only at hst1 hq
      exact fpost_get_runL hwe hens hcan cache (.name defn member place paid) hst1 (mustsRep_mono hst1.ext hst1.pre hms) hq
        (.name hD hmd) (by simp [formSet, hD, hmd]) hAsk
  | @binder _ u k h hk =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hpl : Φ.positions.length = Φ.binders.length := by
      simp [Frame.positions, Frame.binders]
    refine spec_bind (with_call (frame_positions_spec hM.wf (by omega) hΦ)) ?_
    rintro positions ⟨call,hpos⟩
    have stored := positionsAt hM hΦ call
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
        refine fpost_noneL hM hms (.hidden stored ht (by rw [hk.1]; exact hi2) hi2z) ?_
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
        exact fpost_pendingL hwe hens hcan cache hM hms (.binder stored ht (by rw [hk.1]; exact hi2) hi2z) htr
          (fun y Φ' h => by subst h; exact ⟨by simp [formSet, hxt, hp0], .binder hxt hp0⟩)
          (fun v' h => by subst h; simp [formSet, hxt]) hAsk
    · have hnone : Φ.binders[k]? = none := List.getElem?_eq_none (by omega)
      have absent := s1_frame_binder_none heap hM.wf hΦ u (by rw [hk.1]; exact hnone)
      rw [absent, bind_ok]
      exact fpost_noneL hM hms (.unbound stored absent) (by simp [formSet, hnone])
  | project h he hl hs ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_mono (with_call (project_set_specL hwe hc hens hcan cache hM hms hΦ he hl hAsk
      (fun j hj σ hσ => hU _ (.project hj hσ)) hroom)) ?_
    rintro r ⟨call,path,ps', T', a1, a2, a4, a5⟩
    exact ⟨fun empty => .project call (path empty),ps', T', a1, a2, a4, a5⟩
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
      exact fpost_noneL hM hms (.plain hv) (by simp [formSet, hes])
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (with_call (inter_of_specL (es := alloc.vec.Vec.deref v) (E := es) hwe hens cache hM hms hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)
        (fun T' h1 h2 e he' => hAsk T' h1 h2 _ (.and he')) hcan)) ?_
      rintro ⟨r, W1, heap1⟩ ⟨call,path,ps1, T1, hst1, hms1, hok, herr⟩
      dsimp only at hst1 hms1 hok herr
      show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨fun _ => .junction (Or.inl rfl) hv call path,ps1, T1, hst1, hms1, fun s' hs' => ⟨rfl, ?_⟩,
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
      exact fpost_noneL hM hms (.plain hv) (by simp [formSet, hes])
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (with_call (inter_of_specL (es := alloc.vec.Vec.deref v) (E := es) hwe hens cache hM hms hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)
        (fun T' h1 h2 e he' => hAsk T' h1 h2 _ (.or he')) hcan)) ?_
      rintro ⟨r, W1, heap1⟩ ⟨call,path,ps1, T1, hst1, hms1, hok, herr⟩
      dsimp only at hst1 hms1 hok herr
      show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨fun _ => .junction (Or.inr rfl) hv call path,ps1, T1, hst1, hms1, fun s' hs' => ⟨rfl, ?_⟩,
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
    refine spec_bind (with_call (choose_set_specL hwe hens hcan cache hM hms hΦ hd
      (by simpa [alloc.vec.Vec.deref] using hb)
      (fun T' h1 h2 σ hσ => hAsk T' h1 h2 σ (chooseP_needs hσ)))) ?_
    rintro ⟨r, W1, heap1⟩ ⟨call,path,ps1, T1, hst1, hms1, hok, herr⟩
    dsimp only at hst1 hms1 hok herr
    show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨fun _ => .choose call path,ps1, T1, hst1, hms1, fun s' hs' => ⟨rfl, ?_⟩,
      fun y hy => ⟨getErr_imp (fun σ h => chooseP_needs h) (herr y hy), [], by simp, by simp,
        fun z hz => nomatch hz⟩⟩
    simp only [formSet]
    exact hok s' hs'
  | violate h hg' he ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    show (ok (core.result.Result.Ok eval.query.machine.KeySet.All, W, heap, wanted) :
      Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨fun _ => .all,ps, T, MustStepL.refl hM, hms, fun s hs => by cases hs; exact ⟨rfl, rfl⟩,
      fun y hy => by cases hy⟩

end Lemma.Link.QueryMust
