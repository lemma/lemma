module
public import Proofs.Plan.MeasuresOk4

/-! `linked` is `Program.Linked`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mo_shares_symm {P : Program} {m a b : Nat} (h : P.Shares m a b) : P.Shares m b a := by
  obtain ⟨D, E, u, q, hD, hE, h1, h2⟩ := h
  exact ⟨E, D, u, q, hE, hD, h2, h1⟩

theorem mo_rel_symm (P : Program) (m : Nat) (a b : Nat) (h : LinkRel P m a b) : LinkRel P m b a :=
  ⟨h.2.1, h.1, mo_shares_symm h.2.2⟩

theorem mo_rtg_symm {r : Nat → Nat → Prop} (hs : ∀ a b, r a b → r b a) {a b : Nat}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

open SC.DiscoveryWriter

/-- Each new entry is an unseen holder. The queue stays within the
reserved length throughout the search, even on a disconnected graph. -/
theorem connected_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) (hs : Slice Usize) (hne : 0 < hs.val.length)
    (hhs : HoldsOk P m.val hs.val)
    (hs2 : ∀ d, d ∈ hs.val.map (·.val) ↔ d ∈ P.holders m.val) :
    plan.measures.connected rp m hs (alloc.vec.Vec.new _) ⦃ b =>
      b = true ↔ ∀ d ∈ P.holders m.val, ∀ e ∈ P.holders m.val,
        Relation.ReflTransGen (LinkRel P m.val) d e ⦄ := by
  unfold plan.measures.connected
  obtain ⟨h0, hh0⟩ : ∃ h0, hs.val[0]? = some h0 := ⟨_, List.getElem?_eq_getElem hne⟩
  have hiu : hs.index_usize 0#usize = ok h0 := by simp [Slice.index_usize, hh0]
  rw [hiu]
  simp only [bind_ok]
  have room : (alloc.vec.Vec.new Usize).val.length < Usize.max := by simp; scalar_tac
  step with alloc.vec.Vec.push_spec _ h0 room as ⟨seen,hpush⟩
  have hseen : seen.val = [h0] := by simp [hpush]
  have h0m : h0 ∈ hs.val := List.mem_of_getElem? hh0
  have hout := mo_linked_outer h m hs hhs h0 seen 0#usize
    (by rw [hseen]; simp) (by rw [hseen]; intro x hx; simp at hx; subst hx; exact h0m)
    (by rw [hseen]; intro x hx; simp at hx; subst hx; exact Relation.ReflTransGen.refl)
    (by simp) (by intro q' hq'; simp at hq')
  step with hout as ⟨seen1, hp1, hn1, hsb1, hrc1, hcl1⟩
  have hlen : seen1.val.length ≤ hs.val.length := mo_len_le hn1 hsb1
  -- the set of the definitions reached
  have hcover : seen1.val.length = hs.val.length ↔ ∀ y ∈ hs.val, y ∈ seen1.val := by
    constructor
    · intro hl y hy
      by_contra hyn
      have := mo_len_le (seen := y :: seen1.val) (hs := hs.val) (by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hn1⟩
        intro hm
        obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
        exact hyn (by have : z = y := UScalar.eq_of_val_eq hzy; exact this ▸ hz)) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact hsb1 x hx)
      simp at this
      omega
    · intro hall
      have := mo_len_le (seen := hs.val) (hs := seen1.val) hhs.1 hall
      omega
  have hreachall : (∀ y ∈ hs.val, y ∈ seen1.val) ↔
      ∀ d ∈ P.holders m.val, Relation.ReflTransGen (LinkRel P m.val) h0.val d := by
    constructor
    · intro hall d hd
      have := (hs2 d).mpr hd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
      exact hrc1 y (hall y hy)
    · intro hall y hy
      have hrc := hall y.val (hhs.2 y hy)
      -- every definition reached from `h0` is in `seen1`
      have key : ∀ d, Relation.ReflTransGen (LinkRel P m.val) h0.val d →
          ∃ z ∈ seen1.val, z.val = d := by
        intro d hd
        induction hd with
        | refl =>
          obtain ⟨z, hz, hzv⟩ : ∃ z ∈ seen1.val, z = h0 := ⟨h0, by
            obtain ⟨t, ht⟩ := hp1
            rw [← ht, hseen]; simp, rfl⟩
          exact ⟨z, hz, by rw [hzv]⟩
        | @tail b c _ hbc ih =>
          obtain ⟨z, hz, hzv⟩ := ih
          obtain ⟨hb1, hc1, hsh⟩ := hbc
          have hcm : ∃ c' ∈ hs.val, c'.val = c := by
            have := (hs2 c).mpr hc1
            obtain ⟨c', hc, hcv⟩ := List.mem_map.mp this
            exact ⟨c', hc, hcv⟩
          obtain ⟨c', hc, hcv⟩ := hcm
          refine ⟨c', hcl1 z hz c' hc (by rw [hzv, hcv]; exact hsh), hcv⟩
      obtain ⟨z, hz, hzv⟩ := key y.val hrc
      have : z = y := UScalar.eq_of_val_eq hzv
      exact this ▸ hz
  have hlinked1 : (∀ d ∈ P.holders m.val, Relation.ReflTransGen (LinkRel P m.val) h0.val d) ↔
      ∀ d ∈ P.holders m.val, ∀ e ∈ P.holders m.val,
        Relation.ReflTransGen (LinkRel P m.val) d e := by
    constructor
    · intro hall d hd e he
      have h1 : Relation.ReflTransGen (LinkRel P m.val) d h0.val :=
        mo_rtg_symm (mo_rel_symm P m.val) (hall d hd)
      exact h1.trans (hall e he)
    · intro hall d hd
      exact hall h0.val (hhs.2 h0 h0m) d hd
  simp only [decide_eq_true_eq]
  rw [← hlinked1,← hreachall,← hcover]
  exact ⟨fun h => by have := congrArg UScalar.val h; simpa using this,
    fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
theorem linked_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)

    (fit : P.Fits) (m : Usize) :
    Classifies (fun inst state => plan.measures.linked inst state rp m) (P.Linked m.val) false := by
  obtain ⟨hs,collect,hs1,size,hs2⟩ := holders_spec h fit m
  have hhs : HoldsOk P m.val hs.val := by
    refine ⟨?_,fun x hx => (hs2 x.val).mp (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
    rw [List.nodup_iff_pairwise_ne]
    exact hs1.imp (fun h => Nat.ne_of_lt h)
  obtain ⟨empty,test,iff⟩ : ∃ b, hs.is_empty = ok b ∧ (b = true ↔ hs.val.length = 0) :=
    ⟨decide (hs.val.length = 0),rfl,by simp⟩
  have he := iff
  cases empty with
  | true =>
    have hemp : ∀ d, d ∉ P.holders m.val := by
      intro d hd
      have := (hs2 d).mpr hd
      rw [List.length_eq_zero_iff.mp (he.mp rfl)] at this
      simp at this
    refine ⟨true,collect.thenCall (Checks.pure _) ?_ ?_,?_⟩
    · intro M inst state mid call
      simp [plan.measures.linked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,test]
    · intro M inst state reason mid call
      simp [plan.measures.linked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact iff_of_true rfl ⟨fun d hd => (hemp d hd).elim,fun ⟨d,hd⟩ => (hemp d hd).elim⟩
  | false =>
    have ne : 0 < hs.val.length := Nat.pos_of_ne_zero (fun eq => by cases he.mpr eq)
    have nonempty : (P.holders m.val).Nonempty :=
      ⟨hs.val[0].val,(hs2 _).mp (List.mem_map.mpr ⟨_,List.getElem_mem ne,rfl⟩)⟩
    have reserve := Checks.words hs.len (by
      rw [alloc.vec.Vec.len_val]
      have sizeP := fit.1
      unfold Program.size at sizeP
      exact size.trans (le_min (Nat.le_of_lt fit.2.2.1.1) (by omega)))
    obtain ⟨b,search,connected⟩ := spec_imp_exists (connected_proof h m hs.deref
      (by simpa using ne) (by simpa using hhs) (by simpa using hs2))
    obtain ⟨c,constant,shared⟩ := spec_imp_exists (mo_has_constant_spec h m)
    refine ⟨b && c,?_,?_⟩
    · apply collect.thenCall
      case success =>
        intro M inst state mid call
        simp only [plan.measures.linked,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          test,Bool.false_eq_true,ite_false]
        rfl
      case failure =>
        intro M inst state reason mid call
        simp [plan.measures.linked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      apply reserve.thenCall (Checks.pure _)
      · intro M inst state mid call
        cases b <;> simp [call,uncurry,search,constant]
      · intro M inst state reason mid call
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · rw [Bool.and_eq_true,connected,shared]
      exact ⟨fun h => ⟨h.1,fun _ => h.2⟩,fun h => ⟨h.1,h.2 nonempty⟩⟩

end Lemma.Link.Meas
