module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q11Rest

/-! `plan::room` (`query_room`), `fold`: one occurrence adds its cells, reads, materialized ids,
frames and maxima to `Folds` (`FoldsN.step`) and returns its `rrOne` plus its families. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem cl_16' : (16#u128 : U128).val = cl 16 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
theorem cl_5' : (5#u128 : U128).val = cl 5 := by rw [cl_of_le (by unfold planCap; omega)]; rfl


theorem project_sup (M : Nat → Nat → Nat) {ds : alloc.vec.Vec Usize} {s : Finset Nat} {u : Usize}
    {l : Nat} (hs : SetRep ds s) (hl : NatRep u l) :
    (ds.val.map fun d => M d.val u.val).foldr max 0 = s.sup fun dd => M dd l := by
  rw [setRep_finset hs, ← foldr_max_toFinset, List.map_map, hl.1]
  rfl

theorem spec_ite_neg {α : Type} {c : Prop} [Decidable c] {x y : Result α} {Q : α → Prop}
    (h : ¬ c) (hy : y ⦃ Q ⦄) : (if c then x else y) ⦃ Q ⦄ := by
  split
  · exact absurd ‹c› h
  · exact hy

theorem spec_ite_pos {α : Type} {c : Prop} [Decidable c] {x y : Result α} {Q : α → Prop}
    (h : c) (hx : x ⦃ Q ⦄) : (if c then x else y) ⦃ Q ⦄ := by
  split
  · exact hx
  · exact absurd h ‹¬c›

set_option hygiene false in
/-- The maxima, the cells and the places after the reads and the materialized ids of `fold` (the
walk of the program); the names are those of `fold_spec`. -/
macro "fold_maxima" : tactic => `(tactic| (
  step with max_cl out.rdmax rd_w _ _ hX.rdmax hrdw as ⟨k41, hk41⟩
  step with max_cl out.rrmax rr_one _ _ hX.rrmax hrrone' as ⟨k42, hk42⟩
  step with max_cl out.vmax vw.v _ _ hX.vmax hvw.v as ⟨k43, hk43⟩
  step with max_cl out.eimax vw.ei _ _ hX.eimax hvw.ei as ⟨k44, hk44⟩
  step with max_cl out.elmax vw.el _ _ hX.elmax hvw.el as ⟨k45, hk45⟩
  step with max_cl out.famax vw.fa _ _ hX.famax hvw.fa as ⟨k46, hk46⟩
  step with max_cl out.lmax len_a _ _ hX.lmax hlena as ⟨k47, hk47⟩
  obtain ⟨pv, hpv, hpvv⟩ := node_parts_ids _ (by rw [hPRl]; omega)
  rw [hpv]
  simp only [bind_ok]
  step with castU128_cl (alloc.vec.Vec.len pv) as ⟨k49, hk49⟩
  have hk49' : k49.val = cl PL := by
    rw [hk49, alloc.vec.Vec.len_val, ← hPRl, ← hpvv]
    simp [Lemma.Link.ids]
  step with max_cl out.partsmax k49 _ _ hX.partsmax hk49' as ⟨k50, hk50⟩
  step with max_cl out.binmax nops _ _ hX.binmax hnops' as ⟨k48, hk48⟩
  step with sat_add_cl out.cells cells _ _ hX.cells hcellsE as ⟨k51, hk51⟩
  step with sat_add_cl 1#u128 rr_one 1 _ cl_one' hrrone' as ⟨k52, hk52⟩
  step with sat_mul_cl k52 cells _ _ hk52 hcellsE as ⟨k53, hk53⟩
  step with sat_add_cl out.cells_runs k53 _ _ hX.cellsRuns hk53 as ⟨k54, hk54⟩
  step with sat_add_cl out.places f _ _ hX.places hf as ⟨k55, hk55⟩))

set_option hygiene false in
/-- The reads, the materialized ids and `rrfa` of `fold` (the walk of the program), from `hmat`. -/
macro "fold_reads" : tactic => `(tactic| (
  step with sat_add_cl out.rr rr _ _ hX.rr hrrE as ⟨k38, hk38⟩
  step with sat_add_cl out.mat _ _ _ hX.mat hmat as ⟨k39, hk39⟩
  apply spec_bind (Pₘ := fun (q : plan.room.Cnt × U128) => q.1 = vw ∧
    q.2.val = cl (if prod then max X.rrfa RO else X.rrfa))
  · cases prod <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (spec_ok _).mpr ⟨rfl, hX.rrfa⟩
    · step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k41, hk41⟩
      step with max_cl out.rrfa k41 _ _ hX.rrfa hk41 as ⟨k42, hk42⟩
      rw [hk42, hRO]
  rintro ⟨c, k40⟩ ⟨hc, hk40⟩
  dsimp only at hc hk40 ⊢
  subst c))

set_option maxHeartbeats 600000 in
theorem fold_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) [policy : ReadPolicy P]
    (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A) (reg : Bool) (M : Nat → Nat → Nat)
    (e1 mm : Nat) (w : plan.room.Walk) (hw : WalkRep ra P A N reg M e1 mm w) (env : plan.room.Env)
    (o : Occ) (hW : EnvRep rp ra P N env o.W) (hC : EnvRep rp ra P N env o.C) (id : Nat)
    (s : plan.room.Site) (hs : SiteRep rp ra P A N id s o) (out : plan.room.Folds) (n : Nat)
    (X : FoldsN) (hX : FoldsRep P out n X) :
    plan.room.fold w env s out ⦃ r =>
      r.1.val = cl (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa) ∧
      FoldsRep P r.2 n (X.step P A N reg n M e1 mm o) ∧ r.2.root = out.root ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hwa : WfAnnotations ra := hin.2.2.2.1
  obtain ⟨d, W, C, e, a, F, abs, prod⟩ := o
  obtain ⟨node, sa_, f, sa, sabs, ops, kw, kc, vw, vc, count, sprod⟩ := s
  obtain ⟨hn, he, hhas, ha, hf, hsa, habs, hops, hkw, hkc, hkwcl, hvw, hvc, hcount, hprod⟩ := hs
  obtain ⟨hwann, hwreg, hkeys, he1, hmm, hmem, hsup⟩ := hw
  dsimp only at *
  subst sprod
  have hpm : e.parts.length ≤ Usize.max := by
    have := hasExpr_parts_28 hrep hhas
    scalar_tac
  have hopsl : ops.val.length = W.ops.length := by simpa using hops.length_eq
  have hkw0gen : (if decide (kw.length = 0) = true then plan.room.cnt_zero
      else Slice.index_usize kw 0#usize) ⦃ c => ∃ K, CntRep c K ∧
        (0 < e.parts.length → qneedsL e 0 = true → K = kidCnt P A N false W e a 0) ⦄ := by
    by_cases hz : kw.val.length = 0
    · have hz' : decide (kw.length = 0) = true := by simpa using hz
      simp only [hz', ↓reduceIte, cnt_zero_eq]
      refine (spec_ok _).mpr ⟨Cnt.zero, zeroC_rep, fun hp hq => ?_⟩
      obtain ⟨h0, -⟩ := hkw 0 hp hq
      omega
    · have hz' : ¬ decide (kw.length = 0) = true := by simpa using hz
      simp only [hz', ↓reduceIte, Bool.false_eq_true]
      have h0 : 0 < kw.val.length := by omega
      rw [slice_at 0#usize (List.getElem?_eq_getElem h0)]
      refine (spec_ok _).mpr ?_
      by_cases hq : 0 < e.parts.length ∧ qneedsL e 0 = true
      · obtain ⟨h0', hr⟩ := hkw 0 hq.1 hq.2
        exact ⟨_, hr, fun _ _ => rfl⟩
      · obtain ⟨K, hK⟩ := hkwcl _ (List.getElem_mem h0)
        exact ⟨K, hK, fun hp hq' => absurd ⟨hp, hq'⟩ hq⟩
  have hPR := ExprRep.parts_rep he hn
  unfold plan.room.fold
  simp only [hwann]
  step with castU128_cl (Slice.len ops) as ⟨nops, hnops⟩
  have hnops' : nops.val = cl W.ops.length := by rw [hnops, ← hopsl]; rfl
  step with part_or_default_spec ra hwa sa_ a ha 0#usize as ⟨al, hal⟩
  step with len_spec ra sa_ a ha (ann_len_lt ha) as ⟨len_a, hlena⟩
  step with len_spec ra al _ hal (ann_len_lt hal) as ⟨len_al, hlenal⟩
  obtain ⟨t1, ht1, ht1v⟩ := AnnRefRep.total hal
  rw [ht1]
  simp only [bind_ok]
  step with castU128_cl t1 as ⟨total_al, htot⟩
  rw [ht1v] at htot
  step with reads_per_element_spec P w.keys hkeys hn he as ⟨r1, hr1⟩
  -- `sup`: `Room.supRd` of the member of a `given`
  apply spec_bind (Pₘ := fun (r : ir.program.Node × U128) => r.1 = node ∧
    ∀ l fb, e = .given l fb → r.2.val = cl (readSupply P A N W.d l))
  · cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;>
      simp only
    case givenNone | givenSome =>
      step with mem_of_spec w.sup env.d _ as ⟨s1, hs1⟩
      intro l fb h
      cases h
      rw [hs1, hsup, hW.d, (‹NatRep _ _› : NatRep _ _).1]
    all_goals exact (spec_ok _).mpr ⟨rfl, fun l fb h => by cases h⟩
  rintro ⟨node', sp⟩ ⟨hn1, hsp⟩
  dsimp only at hn1 hsp
  subst node'
  step with reads_fixed_spec ra hwa P A N false W w.keys hkeys hn he hpm sa_ a ha kw hkw sp hsp
    as ⟨fixed_w, hfw⟩
  step with reads_fixed_spec ra hwa P A N true C w.keys hkeys hn he hpm sa_ a ha kc hkc sp
    (fun l fb h => by rw [hsp l fb h, ← hW.d, hC.d]) as ⟨fixed_c, hfc⟩
  apply spec_bind (Pₘ := fun (r : U128) => r.val = cl (if reg then F * len (a.parts.getD 0 default)
    else (a.parts.getD 0 default).total + F))
  · cases reg <;> simp only [hwreg, Bool.false_eq_true, ↓reduceIte]
    · exact sat_add_cl total_al f _ _ htot hf
    · exact sat_mul_cl f len_al _ _ hf hlenal
  intro big_l hbl
  apply spec_bind (Pₘ := fun (r : U128) => r.val = cl (if reg then F * len a else a.total + F))
  · cases reg <;> simp only [hwreg, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨t2, ht2, ht2v⟩ := AnnRefRep.total ha
      rw [ht2]
      simp only [bind_ok]
      step with castU128_cl t2 as ⟨i3, hi3⟩
      rw [ht2v] at hi3
      exact sat_add_cl i3 f _ _ hi3 hf
    · exact sat_mul_cl f len_a _ _ hf hlena
  intro big_r hbr
  step with sat_mul_cl f fixed_c _ _ hf hfc as ⟨i2, hi2⟩
  step with sat_mul_cl r1 big_l _ _ hr1 hbl as ⟨i3, hi3⟩
  step with sat_add_cl i2 i3 _ _ hi2 hi3 as ⟨rd_c, hrdc⟩
  step with call_reads_spec P A N true C hn he a fixed_c hfc as ⟨i4, hi4⟩
  step with sat_mul_cl f i4 _ _ hf hi4 as ⟨i5, hi5⟩
  step with sat_add_cl i5 i3 _ _ hi5 hi3 as ⟨rc_c, hrcc⟩
  step with sat_mul_cl r1 len_al _ _ hr1 hlenal as ⟨i6, hi6⟩
  step with sat_add_cl fixed_w i6 _ _ hfw hi6 as ⟨rd_w, hrdw⟩
  step with call_reads_spec P A N false W hn he a fixed_w hfw as ⟨i7, hi7⟩
  step with sat_add_cl i7 i6 _ _ hi7 hi6 as ⟨rc_w, hrcw⟩
  step with shape_spec hn he W nops hnops' as ⟨i8, hi8⟩
  step with sat_add_cl 16#u128 i8 16 _ cl_16' hi8 as ⟨i9, hi9⟩
  step with sat_add_cl 4#u128 nops 4 _ cl_four' hnops' as ⟨i10, hi10⟩
  step with sat_mul_cl 3#u128 i10 3 _ cl_three' hi10 as ⟨i11, hi11⟩
  step with sat_add_cl i9 i11 _ _ hi9 hi11 as ⟨s0, hs0⟩
  step with leaves_spec rp ra P A N hin env C hC hn he sa_ a ha true kc hkc vc hvc as ⟨lam_c, hlamc⟩
  step with leaves_spec rp ra P A N hin env W hW hn he sa_ a ha false kw hkw vw hvw as ⟨lam_w, hlamw⟩
  simp only [core.slice.Slice.is_empty, bind_ok]
  apply spec_bind hkw0gen
  intro kw0 hkw0
  obtain ⟨K0, hK0, hK0e⟩ := hkw0
  -- `key_frames`
  apply spec_bind (Pₘ := fun (r : plan.room.Cnt × U128) =>
    r.1 = kw0 ∧ r.2.val = cl (Occ.keyFrames P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)))
  · cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> simp only [Occ.keyFrames]
    case unique | index =>
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      step with sat_mul_cl kw0.ei w.keys _ _ hK0.ei hkeys as ⟨j1, hj1⟩
      step with sat_mul_cl f j1 _ _ hf hj1 as ⟨kf, hkf⟩
      rw [hkf]; rfl
    all_goals exact (spec_ok _).mpr ⟨rfl, by simp [cl_zero]⟩
  rintro ⟨kw01, kf⟩ ⟨hn2, hkf⟩
  dsimp only at hn2 hkf
  subst kw01
  -- `Occ.cells`
  step with sat_mul_cl f s0 _ _ hf hs0 as ⟨i12, hi12⟩
  step with sat_mul_cl 4#u128 rc_c 4 _ cl_four' hrcc as ⟨i13, hi13⟩
  step with sat_add_cl i12 i13 _ _ hi12 hi13 as ⟨i14, hi14⟩
  step with sat_mul_cl 4#u128 big_r 4 _ cl_four' hbr as ⟨i15, hi15⟩
  step with sat_add_cl i14 i15 _ _ hi14 hi15 as ⟨i16, hi16⟩
  step with sat_mul_cl lam_c i16 _ _ hlamc hi16 as ⟨concrete, hconc⟩
  step with sat_mul_cl lam_w sa _ _ hlamw hsa as ⟨i17, hi17⟩
  step with sat_mul_cl 4#u128 rc_w 4 _ cl_four' hrcw as ⟨i18, hi18⟩
  step with sat_add_cl s0 i18 _ _ hs0 hi18 as ⟨i19, hi19⟩
  step with sat_mul_cl 4#u128 len_a 4 _ cl_four' hlena as ⟨i20, hi20⟩
  step with sat_add_cl i19 i20 _ _ hi19 hi20 as ⟨i21, hi21⟩
  step with sat_mul_cl i17 i21 _ _ hi17 hi21 as ⟨abstract_, habs_⟩
  step with sat_add_cl 5#u128 nops 5 _ cl_5' hnops' as ⟨i22, hi22⟩
  step with sat_mul_cl 3#u128 i22 3 _ cl_three' hi22 as ⟨i23, hi23⟩
  step with sat_mul_cl sa rd_w _ _ hsa hrdw as ⟨i24, hi24⟩
  step with sat_add_cl rd_c i24 _ _ hrdc hi24 as ⟨i25, hi25⟩
  step with sat_mul_cl i23 i25 _ _ hi23 hi25 as ⟨witnesses, hwit⟩
  step with sat_add_cl 16#u128 nops 16 _ cl_16' hnops' as ⟨i26, hi26⟩
  step with sat_mul_cl i26 f _ _ hi26 hf as ⟨i27, hi27⟩
  step with sat_add_cl i27 kf _ _ hi27 hkf as ⟨rules, hrules⟩
  step with sat_add_cl concrete abstract_ _ _ hconc habs_ as ⟨i28, hi28⟩
  step with sat_add_cl i28 witnesses _ _ hi28 hwit as ⟨i29, hi29⟩
  step with sat_add_cl i29 rules _ _ hi29 hrules as ⟨cells, hcells⟩
  have hcellsE : cells.val = cl (Occ.cells P A N reg (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)) := by
    rw [hcells]
    congr 1
    simp only [Occ.cells, Occ.rcC, Occ.rdC, Occ.rcW, Occ.rdW, Occ.R, Occ.L, Occ.al, Room.s0]
    ring_nf
  -- `body`
  apply spec_bind (Pₘ := fun (r : Option (Usize × Usize)) => r.isSome = e.bodyOp?.isSome)
  · cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> simp [plan.occurrences.body_op, Expr.bodyOp?, spec_ok]
  intro ob hob
  -- `extra_one`
  apply spec_bind (Pₘ := fun (r : plan.room.Cnt × U128) => r.1 = kw0 ∧
    r.2.val = cl (extraOne P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)))
  · cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> simp only [extraOne]
    case binder =>
      step with op_at_spec ops W.ops hops _ as ⟨c, hc⟩
      rw [hc.el, (‹NatRep _ _›).1]
    case first | last | find | lookup =>
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      exact (spec_ok _).mpr ⟨rfl, hK0.el⟩
    case unique | index =>
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      step with sat_mul_cl kw0.ei w.keys _ _ hK0.ei hkeys as ⟨j1, hj1⟩
      step with sat_add_cl kw0.el j1 _ _ hK0.el hj1 as ⟨eo, heo⟩
      rw [heo]; rfl
    all_goals exact (spec_ok _).mpr ⟨rfl, by simp [cl_zero]⟩
  rintro ⟨kw02, eo⟩ ⟨hk2, heo⟩
  dsimp only at hk2 heo
  subst kw02
  step with sat_add_cl rd_w eo _ _ hrdw heo as ⟨i30, hi30⟩
  apply spec_bind (Pₘ := fun (r : U128) => r.val = cl (if e.bodyOp?.isSome then 2 else 0))
  · cases ob with
    | none => exact (spec_ok _).mpr (by rw [← hob]; simp [cl_zero])
    | some x => exact (spec_ok _).mpr (by rw [← hob]; simp [cl_two])
  intro i31 hi31
  step with sat_add_cl i30 i31 _ _ hi30 hi31 as ⟨rr_one, hrrone⟩
  have hrrone' : rr_one.val = cl (Occ.rrOne P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)) := by
    rw [hrrone, rrOne_eq]
    rfl
  obtain ⟨RO, hRO⟩ : ∃ x, x = Occ.rrOne P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ) + (cnt P A N W e a).fa := ⟨_, rfl⟩
  obtain ⟨MG, hMG⟩ : ∃ x, x = matG P A N M e1 mm (⟨d, W, C, e, a, F, abs, prod⟩ : Occ) := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ x, x = e.parts.length := ⟨_, rfl⟩
  have hPRl : (nodeParts node).length = PL := by rw [hPR.length_eq, hPL]
  have hPLm : PL ≤ Usize.max := by rw [hPL]; exact hpm
  cases reg
  · -- the walk of the program
    refine spec_ite_neg (by simp [hwreg]) ?_
    step with sat_mul_cl f kw0.el _ _ hf hK0.el as ⟨el_s, hels⟩
    apply spec_bind (Pₘ := fun (r : U128) => r.val = cl (extraRR P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)))
    · cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> simp only [extraRR]
      case binder =>
        step with abs_t_spec sabs abs habs _ as ⟨t, ht⟩
        rw [ht, (‹NatRep _ _›).1]; rfl
      case first | last | find | lookup =>
        obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
        refine (spec_ok _).mpr ?_
        rw [hels]; rfl
      case unique | index =>
        obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
        step with sat_mul_cl kw0.ei w.keys _ _ hK0.ei hkeys as ⟨j1, hj1⟩
        step with sat_mul_cl f j1 _ _ hf hj1 as ⟨j2, hj2⟩
        step with sat_add_cl el_s j2 _ _ hels hj2 as ⟨j3, hj3⟩
        rw [hj3]; rfl
      all_goals exact (spec_ok _).mpr (by simp [cl_zero])
    intro extra hextra
    step with sat_add_cl rd_c i24 _ _ hrdc hi24 as ⟨i35, hi35⟩
    step with sat_add_cl i35 extra _ _ hi35 hextra as ⟨i36, hi36⟩
    apply spec_bind (Pₘ := fun (r : U128) => r.val = cl (if e.bodyOp?.isSome then 2 * F else 0))
    · cases ob with
      | none => exact (spec_ok _).mpr (by rw [← hob]; simp [cl_zero])
      | some x =>
        have hb : e.bodyOp?.isSome = true := by rw [← hob]; rfl
        simp only [Option.isSome_some, ↓reduceIte, hb]
        exact sat_mul_cl 2#u128 f 2 _ cl_two' hf
    intro i37 hi37
    step with sat_add_cl i36 i37 _ _ hi36 hi37 as ⟨rr, hrr⟩
    have hrrE : rr.val = cl (Occ.rr P A N (⟨d, W, C, e, a, F, abs, prod⟩ : Occ)) := by
      rw [hrr, rr_eq]
      rfl
    cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> dsimp only
    case binder =>
      step with abs_t_spec sabs abs habs _ as ⟨t, ht⟩
      step with sat_mul_cl t w.e1 _ _ ht he1 as ⟨mat, hmat0⟩
      have hmat : mat.val = cl MG := by rw [hmat0, hMG, (‹NatRep _ _›).1]; rfl
      exact foldRest_spec P A N n M e1 mm _ out X hX vw prod f _ rr mat rr_one
        rd_w len_a cells hrrE (by rw [hmat, hMG]) hrrone' hvw rfl hrdw hlena (hPRl.trans hPL)
        (hPL ▸ hPLm) hcellsE hf rfl rfl
    case project =>
      step with fold_loop1_spec w.mem M hmem _ _ as ⟨best, hbest⟩
      obtain ⟨hkc0l, hkc0r⟩ := hkc 0 (by simp [Expr.parts]) (by simp [qneedsL])
      step with kid_at kc 0#usize _ hkc0l hkc0r as ⟨kc0, hkc0⟩
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      step with sat_mul_cl f kc0.v _ _ hf hkc0.v as ⟨j38, hj38⟩
      step with sat_mul_cl sa kw0.v _ _ hsa hK0.v as ⟨j39, hj39⟩
      step with sat_add_cl j38 j39 _ _ hj38 hj39 as ⟨j40, hj40⟩
      step with sat_add_cl 1#u128 best 1 _ cl_one' hbest as ⟨j41, hj41⟩
      step with sat_mul_cl j40 j41 _ _ hj40 hj41 as ⟨mat, hmat0⟩
      have hmat : mat.val = cl MG := by
        rw [hmat0, hMG, project_sup M ‹SetRep _ _› ‹NatRep _ _›]
        rfl
      exact foldRest_spec P A N n M e1 mm _ out X hX vw prod f _ rr mat rr_one
        rd_w len_a cells hrrE (by rw [hmat, hMG]) hrrone' hvw rfl hrdw hlena (hPRl.trans hPL)
        (hPL ▸ hPLm) hcellsE hf rfl rfl
    case first | last | find | lookup =>
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      step with sat_mul_cl el_s w.e1 _ _ hels he1 as ⟨mat, hmat0⟩
      have hmat : mat.val = cl MG := by rw [hmat0, hMG]; rfl
      exact foldRest_spec P A N n M e1 mm _ out X hX vw prod f _ rr mat rr_one
        rd_w len_a cells hrrE (by rw [hmat, hMG]) hrrone' hvw rfl hrdw hlena (hPRl.trans hPL)
        (hPL ▸ hPLm) hcellsE hf rfl rfl
    case unique | index =>
      obtain rfl := hK0e (by simp [Expr.parts]) (by simp [qneedsL])
      step with sat_mul_cl el_s w.e1 _ _ hels he1 as ⟨j38, hj38⟩
      step with sat_mul_cl kw0.ei w.keys _ _ hK0.ei hkeys as ⟨j39, hj39⟩
      step with sat_mul_cl f j39 _ _ hf hj39 as ⟨j40, hj40⟩
      step with sat_add_cl 1#u128 w.mem_max 1 _ cl_one' hmm as ⟨j41, hj41⟩
      step with sat_mul_cl j40 j41 _ _ hj40 hj41 as ⟨j42, hj42⟩
      step with sat_add_cl j38 j42 _ _ hj38 hj42 as ⟨mat, hmat0⟩
      have hmat : mat.val = cl MG := by rw [hmat0, hMG]; rfl
      exact foldRest_spec P A N n M e1 mm _ out X hX vw prod f _ rr mat rr_one
        rd_w len_a cells hrrE (by rw [hmat, hMG]) hrrone' hvw rfl hrdw hlena (hPRl.trans hPL)
        (hPL ▸ hPLm) hcellsE hf rfl rfl
    case apply =>
      have hmat : (0#u128 : U128).val = cl MG := by rw [hMG]; simp [matG, cl_zero]
      fold_reads
      fold_maxima
      rename_i g nn args dl nl ars hgd hnn hars hh
      obtain ⟨hcnt, hkK⟩ := hcount dl nl ars rfl
      have hlab := argsRep_labels hhas hars
      have hmin : min args.val.length count.val = min ars.length a.parts.length := by
        have := (argsRep_label hars).1
        simp only [Expr.parts, List.length_map] at hcnt
        omega
      have h2 := argsAt_eq hars P A N ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩ dl nl rfl
      dsimp only at h2
      by_cases hg : g < alloc.vec.Vec.len out.args
      · have hgn : g.val < n := by
          have := (vec_len_lt _ _).mp hg
          rw [hX.len] at this
          exact this
        have hdn : dl < n := hgd.1 ▸ hgn
        refine spec_ite_pos hg ?_
        step with fold_loop2_spec kw count out.args g args n X.args
          (kidCnt P A N false W (.apply dl nl ars) a) hX.args hX.len hgn hX.ok hlab (hrep.1)
          (fun j hj => hkK j (by omega)) as ⟨v1, hv1, hv2, hv3⟩
        rw [hgd.1, hmin, h2] at hv1
        have hargs : TabRep v1.val (FoldsN.step P A N false n M e1 mm X
            ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩).args := by
          simp only [FoldsN.step, hdn, ↓reduceIte]
          exact hv1
        step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k56, hk56⟩
        exact ⟨hk56, ⟨hk43, hk44, hk45, hk46, hk47, by rw [hk50, hPL]; rfl, by rw [hk48]; rfl, hk41, hk42, hk51, hk38,
          by rw [hk39, hMG]; rfl, hk55, by rw [hk40, hRO]; rfl, hargs, hv2, hv3, hk54⟩⟩
      · have hgn : ¬ g.val < n := by
          have := fun h => hg ((vec_len_lt _ _).mpr h)
          rw [hX.len] at this
          exact this
        have hdn : ¬ dl < n := hgd.1 ▸ hgn
        refine spec_ite_neg hg ?_
        have hargs : TabRep out.args.val (FoldsN.step P A N false n M e1 mm X
            ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩).args := by
          simp only [FoldsN.step, hdn, ↓reduceIte]
          exact hX.args
        step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k56, hk56⟩
        exact ⟨hk56, ⟨hk43, hk44, hk45, hk46, hk47, by rw [hk50, hPL]; rfl, by rw [hk48]; rfl, hk41, hk42, hk51, hk38,
          by rw [hk39, hMG]; rfl, hk55, by rw [hk40, hRO]; rfl, hargs, hX.len, hX.ok, hk54⟩⟩
    all_goals
      have hmat : (0#u128 : U128).val = cl MG := by rw [hMG]; simp [matG, cl_zero]
      exact foldRest_spec P A N n M e1 mm _ out X hX vw prod f _ rr 0#u128 rr_one
        rd_w len_a cells hrrE (by rw [hmat, hMG]) hrrone' hvw rfl hrdw hlena (hPRl.trans hPL)
        (hPL ▸ hPLm) hcellsE hf rfl rfl
  · -- a region
    refine spec_ite_pos (by simp [hwreg]) ?_
    step with sat_add_cl out.cells cells _ _ hX.cells hcellsE as ⟨k32, hk32⟩
    step with sat_add_cl 1#u128 rr_one 1 _ cl_one' hrrone' as ⟨k33, hk33⟩
    step with sat_mul_cl k33 cells _ _ hk33 hcellsE as ⟨k34, hk34⟩
    step with sat_add_cl out.cells_runs k34 _ _ hX.cellsRuns hk34 as ⟨k35, hk35⟩
    step with sat_add_cl out.places f _ _ hX.places hf as ⟨k36, hk36⟩
    cases he <;> (obtain rfl := Option.some.inj (hn.symm.trans ‹rp.exprs.nodes.val[id]? = some _›)) <;> dsimp only
    case apply =>
      rename_i g nn args dl nl ars hgd hnn hars hh
      obtain ⟨hcnt, hkK⟩ := hcount dl nl ars rfl
      have hlab := argsRep_labels hhas hars
      have hmin : min args.val.length count.val = min ars.length a.parts.length := by
        have := (argsRep_label hars).1
        simp only [Expr.parts, List.length_map] at hcnt
        omega
      have h2 := argsAt_eq hars P A N ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩ dl nl rfl
      dsimp only at h2
      by_cases hg : g < alloc.vec.Vec.len out.args
      · have hgn : g.val < n := by
          have := (vec_len_lt _ _).mp hg
          rw [hX.len] at this
          exact this
        have hdn : dl < n := hgd.1 ▸ hgn
        refine spec_ite_pos hg ?_
        step with fold_loop0_spec kw count out.args g args n X.args
          (kidCnt P A N false W (.apply dl nl ars) a) hX.args hX.len hgn hX.ok hlab (hrep.1)
          (fun j hj => hkK j (by omega)) as ⟨v1, hv1, hv2, hv3⟩
        rw [hgd.1, hmin, h2] at hv1
        have hargs : TabRep v1.val (FoldsN.step P A N true n M e1 mm X
            ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩).args := by
          simp only [FoldsN.step, hdn, ↓reduceIte]
          exact hv1
        step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k37, hk37⟩
        exact ⟨hk37, ⟨hX.vmax, hX.eimax, hX.elmax, hX.famax, hX.lmax, hX.partsmax, hX.binmax, hX.rdmax,
          hX.rrmax, hk32, hX.rr, hX.mat, hk36, hX.rrfa, hargs, hv2, hv3, hk35⟩⟩
      · have hgn : ¬ g.val < n := by
          have := fun h => hg ((vec_len_lt _ _).mpr h)
          rw [hX.len] at this
          exact this
        have hdn : ¬ dl < n := hgd.1 ▸ hgn
        refine spec_ite_neg hg ?_
        have hargs : TabRep out.args.val (FoldsN.step P A N true n M e1 mm X
            ⟨d, W, C, .apply dl nl ars, a, F, abs, prod⟩).args := by
          simp only [FoldsN.step, hdn, ↓reduceIte]
          exact hX.args
        step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k37, hk37⟩
        exact ⟨hk37, ⟨hX.vmax, hX.eimax, hX.elmax, hX.famax, hX.lmax, hX.partsmax, hX.binmax, hX.rdmax,
          hX.rrmax, hk32, hX.rr, hX.mat, hk36, hX.rrfa, hargs, hX.len, hX.ok, hk35⟩⟩
    all_goals
      step with sat_add_cl rr_one vw.fa _ _ hrrone' hvw.fa as ⟨k37, hk37⟩
      exact ⟨hk37, ⟨hX.vmax, hX.eimax, hX.elmax, hX.famax, hX.lmax, hX.partsmax, hX.binmax, hX.rdmax,
        hX.rrmax, hk32, hX.rr, hX.mat, hk36, hX.rrfa, hX.args, hX.len, hX.ok, hk35⟩⟩

end Lemma.Link.RoomQ
