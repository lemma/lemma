module
public import Proofs.Steps.ListsExprFun

/-! An id of the heap stands for one value, thunk, instance, frame, path, subject,
source and outcome. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem cell_eq {cs : List eval.heap.Cell} {i : Nat} {a b : eval.heap.Cell}
    (h : cs[i]? = some a) (h' : cs[i]? = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

theorem optNatRep_fun {o : Option Usize} {a b : Option Nat} (h : OptNatRep o a)
    (h' : OptNatRep o b) : a = b := by
  cases o <;> cases a <;> cases b <;> simp_all [OptNatRep]
  exact natRep_fun h h'

theorem segRep_fun {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g) (h' : SegRep s g') :
    g = g' := by
  cases s <;> cases g <;> cases g' <;> simp_all [SegRep]
  all_goals first | exact natRep_fun ‹_› ‹_› | simp_all [WordRep]

theorem pathFun {heap : eval.heap.Heap} {i : Nat} {k : Key} (h : PathRep heap i k) :
    ∀ k', PathRep heap i k' → k = k' := by
  induction h with
  | nil h =>
    intro k' hk'
    cases hk' with
    | nil _ => rfl
    | push h' _ _ => rw [h] at h'; cases h'
  | push h hp hs ih =>
    intro k' hk'
    cases hk' with
    | nil h' => rw [h] at h'; cases h'
    | push h' hp' hs' =>
      have e := cell_eq h h'
      cases e
      rw [ih _ hp', segRep_fun hs hs']

theorem dimListRep_fun {v : List (Usize × I64)} {d d' : Dimension} (h : DimListRep v d)
    (h' : DimListRep v d') : d = d' :=
  Finsupp.ext fun m => by rw [h.2.2 m, h'.2.2 m]

/-- The measure of an amount in a cell stands for one measure. -/
theorem cellMeasRep_fun {heap : eval.heap.Heap} {m : eval.heap.Measure} {n n' : Meas}
    (h : CellMeasRep heap m n) (h' : CellMeasRep heap m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp only [CellMeasRep] at h h' ⊢
  rw [dimListRep_fun h.2 h'.2]

/-- The number of a cell stands for one representation. -/
theorem numberRep_fun {heap : eval.heap.Heap} {x : eval.heap.Number}
    {r r' : math.rationals.Rational} (h : NumberRep heap x r) (h' : NumberRep heap x r') :
    r = r' := by
  cases x with
  | Small s => simp only [NumberRep] at h h'; rw [h, h']
  | Large neg s n =>
    obtain ⟨p, rfl, hn, -, -, hnum, hden⟩ := h
    obtain ⟨p', rfl, hn', -, -, hnum', hden'⟩ := h'
    obtain ⟨a, ⟨na⟩, ⟨da⟩⟩ := p
    obtain ⟨b, ⟨nb⟩, ⟨db⟩⟩ := p'
    simp only at hn hn' hnum hnum' hden hden'
    subst hn hn'
    rw [(alloc.vec.Vec.eq_iff na nb).mpr (hnum.trans hnum'.symm),
      (alloc.vec.Vec.eq_iff da db).mpr (hden.trans hden'.symm)]

private theorem quad_eq {d : ℚ} {a b : Quadratic d}
    (c : a.constant = b.constant) (k : a.coefficient = b.coefficient) : a = b := by
  cases a; cases b; congr

private theorem pair_eq {d e : ℚ} {a b : Biquadratic d e}
    (c : a.constant = b.constant) (k : a.coefficient = b.coefficient) : a = b := by
  cases a; cases b; congr

theorem valueFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {v : Value}
    (h : ValueRep nodes heap i v) : ∀ z, ValueRep nodes heap i z → v = z := by
  refine ValueRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes heap i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes heap i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes heap i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes heap i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes heap a b' → b = b')
    (motive_6 := fun vs a b _ => ∀ b', RowsRep nodes heap vs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes heap) a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes heap) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i x r q h hr hv hq z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' hr' hv' hq' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr']
  case k_amt =>
    intro i x r m q n h hr hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' m' n' hr' hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr', cellMeasRep_fun hm hm']
  case k_radical =>
    intro i id s d a D h hm hd _ _ _ ic ik ir z hz
    cases hz with
    | radical h' hm' _ c k r =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er dm
      subst_vars
      exact congrArg (fun q => Value.radical (.single _ q) _) (quad_eq ec ek)
    | _ => simp_all
  case k_pair =>
    intro i id s d e a D h hm hd he _ _ _ _ _ _ ic ik ir iz it iu z hz
    cases hz with
    | pair h' hm' _ _ c k r z t u =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      have ez := iz _ z
      have et := it _ t
      have eu := iu _ u
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er ez et eu dm
      subst_vars
      exact congrArg (fun q => Value.radical (.pair _ _ q) _) (pair_eq (quad_eq ec ek) (quad_eq ez et))
    | _ => simp_all
  case k_text =>
    intro i s ps h hs hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i s ts h hs ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i ts' ht' h'
    cases cell_eq h h'
    rw [ih _ ht']
  case k_inst =>
    intro i j I h hj ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' hj' h'
    cases cell_eq h h'
    rw [ih _ hj']
  case k_keyed =>
    intro i s v rl h hs hv hr ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i rl' hr' h'
    cases cell_eq h h'
    rw [ih _ hr']
  case k_ready =>
    intro i v x h hv ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hv' h'
    cases cell_eq h h'
    rw [ih _ hv']
  case k_pending =>
    intro i e f x Φ h he hf ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' Φ' he' hf' h'
    cases cell_eq h h'
    rw [exprFun he _ he', ih _ hf']
  case k_mk =>
    intro i d p s dl k al h hd hp hs ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' hs' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_root =>
    intro i j o I ol h hj ho ihj z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' ol' hj' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', optNatRep_fun ho ho']
  case k_cons =>
    intro i j p o b I bl ol t n e h hj ho ht hn he hp ihj iht ihp z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' bl' ol' t' n' e' hj' ho' ht' hn' he' hp' h'
    cases cell_eq h h'
    have hI := ihj _ hj'
    subst hI
    have hb := ihp _ hp'
    injection hb with _ hbl hol
    rw [iht _ ht', (hn.1.symm.trans hn'.1), exprFun he _ he', hbl, hol]
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_rowsNil =>
    intro vs z hz
    cases hz; rfl
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hs' hk' hr'
    rw [ihi _ hi', ihk _ hk', ihr _ hr']
  case k_thNil =>
    intro z hz
    cases hz; rfl
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']
  case k_vNil =>
    intro z hz
    cases hz; rfl
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']

theorem thunkFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {v : Ir.Thunk}
    (h : ThunkRep nodes heap i v) : ∀ z, ThunkRep nodes heap i z → v = z := by
  refine ThunkRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes heap i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes heap i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes heap i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes heap i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes heap a b' → b = b')
    (motive_6 := fun vs a b _ => ∀ b', RowsRep nodes heap vs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes heap) a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes heap) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i x r q h hr hv hq z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' hr' hv' hq' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr']
  case k_amt =>
    intro i x r m q n h hr hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' m' n' hr' hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr', cellMeasRep_fun hm hm']
  case k_radical =>
    intro i id s d a D h hm hd _ _ _ ic ik ir z hz
    cases hz with
    | radical h' hm' _ c k r =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er dm
      subst_vars
      exact congrArg (fun q => Value.radical (.single _ q) _) (quad_eq ec ek)
    | _ => simp_all
  case k_pair =>
    intro i id s d e a D h hm hd he _ _ _ _ _ _ ic ik ir iz it iu z hz
    cases hz with
    | pair h' hm' _ _ c k r z t u =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      have ez := iz _ z
      have et := it _ t
      have eu := iu _ u
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er ez et eu dm
      subst_vars
      exact congrArg (fun q => Value.radical (.pair _ _ q) _) (pair_eq (quad_eq ec ek) (quad_eq ez et))
    | _ => simp_all
  case k_text =>
    intro i s ps h hs hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i s ts h hs ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i ts' ht' h'
    cases cell_eq h h'
    rw [ih _ ht']
  case k_inst =>
    intro i j I h hj ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' hj' h'
    cases cell_eq h h'
    rw [ih _ hj']
  case k_keyed =>
    intro i s v rl h hs hv hr ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i rl' hr' h'
    cases cell_eq h h'
    rw [ih _ hr']
  case k_ready =>
    intro i v x h hv ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hv' h'
    cases cell_eq h h'
    rw [ih _ hv']
  case k_pending =>
    intro i e f x Φ h he hf ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' Φ' he' hf' h'
    cases cell_eq h h'
    rw [exprFun he _ he', ih _ hf']
  case k_mk =>
    intro i d p s dl k al h hd hp hs ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' hs' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_root =>
    intro i j o I ol h hj ho ihj z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' ol' hj' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', optNatRep_fun ho ho']
  case k_cons =>
    intro i j p o b I bl ol t n e h hj ho ht hn he hp ihj iht ihp z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' bl' ol' t' n' e' hj' ho' ht' hn' he' hp' h'
    cases cell_eq h h'
    have hI := ihj _ hj'
    subst hI
    have hb := ihp _ hp'
    injection hb with _ hbl hol
    rw [iht _ ht', (hn.1.symm.trans hn'.1), exprFun he _ he', hbl, hol]
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_rowsNil =>
    intro vs z hz
    cases hz; rfl
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hs' hk' hr'
    rw [ihi _ hi', ihk _ hk', ihr _ hr']
  case k_thNil =>
    intro z hz
    cases hz; rfl
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']
  case k_vNil =>
    intro z hz
    cases hz; rfl
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']

theorem instanceFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {v : Instance}
    (h : InstanceRep nodes heap i v) : ∀ z, InstanceRep nodes heap i z → v = z := by
  refine InstanceRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes heap i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes heap i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes heap i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes heap i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes heap a b' → b = b')
    (motive_6 := fun vs a b _ => ∀ b', RowsRep nodes heap vs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes heap) a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes heap) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i x r q h hr hv hq z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' hr' hv' hq' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr']
  case k_amt =>
    intro i x r m q n h hr hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' m' n' hr' hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr', cellMeasRep_fun hm hm']
  case k_radical =>
    intro i id s d a D h hm hd _ _ _ ic ik ir z hz
    cases hz with
    | radical h' hm' _ c k r =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er dm
      subst_vars
      exact congrArg (fun q => Value.radical (.single _ q) _) (quad_eq ec ek)
    | _ => simp_all
  case k_pair =>
    intro i id s d e a D h hm hd he _ _ _ _ _ _ ic ik ir iz it iu z hz
    cases hz with
    | pair h' hm' _ _ c k r z t u =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      have ez := iz _ z
      have et := it _ t
      have eu := iu _ u
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er ez et eu dm
      subst_vars
      exact congrArg (fun q => Value.radical (.pair _ _ q) _) (pair_eq (quad_eq ec ek) (quad_eq ez et))
    | _ => simp_all
  case k_text =>
    intro i s ps h hs hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i s ts h hs ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i ts' ht' h'
    cases cell_eq h h'
    rw [ih _ ht']
  case k_inst =>
    intro i j I h hj ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' hj' h'
    cases cell_eq h h'
    rw [ih _ hj']
  case k_keyed =>
    intro i s v rl h hs hv hr ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i rl' hr' h'
    cases cell_eq h h'
    rw [ih _ hr']
  case k_ready =>
    intro i v x h hv ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hv' h'
    cases cell_eq h h'
    rw [ih _ hv']
  case k_pending =>
    intro i e f x Φ h he hf ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' Φ' he' hf' h'
    cases cell_eq h h'
    rw [exprFun he _ he', ih _ hf']
  case k_mk =>
    intro i d p s dl k al h hd hp hs ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' hs' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_root =>
    intro i j o I ol h hj ho ihj z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' ol' hj' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', optNatRep_fun ho ho']
  case k_cons =>
    intro i j p o b I bl ol t n e h hj ho ht hn he hp ihj iht ihp z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' bl' ol' t' n' e' hj' ho' ht' hn' he' hp' h'
    cases cell_eq h h'
    have hI := ihj _ hj'
    subst hI
    have hb := ihp _ hp'
    injection hb with _ hbl hol
    rw [iht _ ht', (hn.1.symm.trans hn'.1), exprFun he _ he', hbl, hol]
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_rowsNil =>
    intro vs z hz
    cases hz; rfl
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hs' hk' hr'
    rw [ihi _ hi', ihk _ hk', ihr _ hr']
  case k_thNil =>
    intro z hz
    cases hz; rfl
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']
  case k_vNil =>
    intro z hz
    cases hz; rfl
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']

theorem frameFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {v : Frame}
    (h : FrameRep nodes heap i v) : ∀ z, FrameRep nodes heap i z → v = z := by
  refine FrameRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes heap i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes heap i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes heap i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes heap i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes heap a b' → b = b')
    (motive_6 := fun vs a b _ => ∀ b', RowsRep nodes heap vs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes heap) a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes heap) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i x r q h hr hv hq z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' hr' hv' hq' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr']
  case k_amt =>
    intro i x r m q n h hr hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' r' m' n' hr' hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', numberRep_fun hr hr', cellMeasRep_fun hm hm']
  case k_radical =>
    intro i id s d a D h hm hd _ _ _ ic ik ir z hz
    cases hz with
    | radical h' hm' _ c k r =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er dm
      subst_vars
      exact congrArg (fun q => Value.radical (.single _ q) _) (quad_eq ec ek)
    | _ => simp_all
  case k_pair =>
    intro i id s d e a D h hm hd he _ _ _ _ _ _ ic ik ir iz it iu z hz
    cases hz with
    | pair h' hm' _ _ c k r z t u =>
      cases cell_eq h h'
      have dm := cellMeasRep_fun hm hm'
      have ec := ic _ c
      have ek := ik _ k
      have er := ir _ r
      have ez := iz _ z
      have et := it _ t
      have eu := iu _ u
      simp only [Value.num.injEq, Meas.dimension.injEq] at ec ek er ez et eu dm
      subst_vars
      exact congrArg (fun q => Value.radical (.pair _ _ q) _) (pair_eq (quad_eq ec ek) (quad_eq ez et))
    | _ => simp_all
  case k_text =>
    intro i s ps h hs hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i s ts h hs ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i ts' ht' h'
    cases cell_eq h h'
    rw [ih _ ht']
  case k_inst =>
    intro i j I h hj ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' hj' h'
    cases cell_eq h h'
    rw [ih _ hj']
  case k_keyed =>
    intro i s v rl h hs hv hr ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i rl' hr' h'
    cases cell_eq h h'
    rw [ih _ hr']
  case k_ready =>
    intro i v x h hv ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hv' h'
    cases cell_eq h h'
    rw [ih _ hv']
  case k_pending =>
    intro i e f x Φ h he hf ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' Φ' he' hf' h'
    cases cell_eq h h'
    rw [exprFun he _ he', ih _ hf']
  case k_mk =>
    intro i d p s dl k al h hd hp hs ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' hs' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_root =>
    intro i j o I ol h hj ho ihj z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' ol' hj' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', optNatRep_fun ho ho']
  case k_cons =>
    intro i j p o b I bl ol t n e h hj ho ht hn he hp ihj iht ihp z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i I' bl' ol' t' n' e' hj' ho' ht' hn' he' hp' h'
    cases cell_eq h h'
    have hI := ihj _ hj'
    subst hI
    have hb := ihp _ hp'
    injection hb with _ hbl hol
    rw [iht _ ht', (hn.1.symm.trans hn'.1), exprFun he _ he', hbl, hol]
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_rowsNil =>
    intro vs z hz
    cases hz; rfl
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hs' hk' hr'
    rw [ihi _ hi', ihk _ hk', ihr _ hr']
  case k_thNil =>
    intro z hz
    cases hz; rfl
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']
  case k_vNil =>
    intro z hz
    cases hz; rfl
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']

end Lemma.Link.Lists
