module
public import Proofs.Steps.ListsExprFun

/-! Package S3: an id of the heap stands for one value, thunk, instance, frame, path, subject,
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
  all_goals exact natRep_fun ‹_› ‹_›

theorem pathFun {cs : List eval.heap.Cell} {i : Nat} {k : Key} (h : PathRep cs i k) :
    ∀ k', PathRep cs i k' → k = k' := by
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

theorem valueFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat} {v : Value}
    (h : ValueRep nodes cs i v) : ∀ z, ValueRep nodes cs i z → v = z := by
  refine ValueRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes cs i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes cs i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes cs i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes cs i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cs a b' → b = b')
    (motive_6 := fun a b _ => ∀ b', BindsRep nodes cs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', RowsRep nodes cs a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cs) a b' → b = b')
    (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cs) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i r q h hv hq z hz
    cases hz <;> simp_all
  case k_amt =>
    intro i r m q n h hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', measRep_fun hm hm']
  case k_text =>
    intro i v ps h hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i v ts h ht ih z hz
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
    intro i rows rl h hr ih z hz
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
    intro i d p args dl k al h hd hp ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_frame =>
    intro i j bs o I bl ol h hj hb ho ihj ihb z hz
    cases hz
    rename_i I' bl' ol' hj' hb' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', ihb _ hb', optNatRep_fun ho ho']
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_bindsNil =>
    intro z hz
    cases hz; rfl
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr z hz
    cases hz
    rename_i t' j' e' rest' ht' hj' he' hr'
    rw [iht _ ht', natRep_fun hj hj', exprFun he _ he', ihr _ hr']
  case k_rowsNil =>
    intro z hz
    cases hz; rfl
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hk' hr'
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

theorem thunkFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat} {v : Ir.Thunk}
    (h : ThunkRep nodes cs i v) : ∀ z, ThunkRep nodes cs i z → v = z := by
  refine ThunkRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes cs i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes cs i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes cs i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes cs i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cs a b' → b = b')
    (motive_6 := fun a b _ => ∀ b', BindsRep nodes cs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', RowsRep nodes cs a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cs) a b' → b = b')
    (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cs) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i r q h hv hq z hz
    cases hz <;> simp_all
  case k_amt =>
    intro i r m q n h hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', measRep_fun hm hm']
  case k_text =>
    intro i v ps h hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i v ts h ht ih z hz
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
    intro i rows rl h hr ih z hz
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
    intro i d p args dl k al h hd hp ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_frame =>
    intro i j bs o I bl ol h hj hb ho ihj ihb z hz
    cases hz
    rename_i I' bl' ol' hj' hb' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', ihb _ hb', optNatRep_fun ho ho']
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_bindsNil =>
    intro z hz
    cases hz; rfl
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr z hz
    cases hz
    rename_i t' j' e' rest' ht' hj' he' hr'
    rw [iht _ ht', natRep_fun hj hj', exprFun he _ he', ihr _ hr']
  case k_rowsNil =>
    intro z hz
    cases hz; rfl
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hk' hr'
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

theorem instanceFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat} {v : Instance}
    (h : InstanceRep nodes cs i v) : ∀ z, InstanceRep nodes cs i z → v = z := by
  refine InstanceRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes cs i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes cs i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes cs i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes cs i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cs a b' → b = b')
    (motive_6 := fun a b _ => ∀ b', BindsRep nodes cs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', RowsRep nodes cs a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cs) a b' → b = b')
    (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cs) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i r q h hv hq z hz
    cases hz <;> simp_all
  case k_amt =>
    intro i r m q n h hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', measRep_fun hm hm']
  case k_text =>
    intro i v ps h hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i v ts h ht ih z hz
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
    intro i rows rl h hr ih z hz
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
    intro i d p args dl k al h hd hp ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_frame =>
    intro i j bs o I bl ol h hj hb ho ihj ihb z hz
    cases hz
    rename_i I' bl' ol' hj' hb' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', ihb _ hb', optNatRep_fun ho ho']
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_bindsNil =>
    intro z hz
    cases hz; rfl
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr z hz
    cases hz
    rename_i t' j' e' rest' ht' hj' he' hr'
    rw [iht _ ht', natRep_fun hj hj', exprFun he _ he', ihr _ hr']
  case k_rowsNil =>
    intro z hz
    cases hz; rfl
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hk' hr'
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

theorem frameFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat} {v : Frame}
    (h : FrameRep nodes cs i v) : ∀ z, FrameRep nodes cs i z → v = z := by
  refine FrameRep.rec
    (motive_1 := fun i x _ => ∀ z, ValueRep nodes cs i z → x = z)
    (motive_2 := fun i x _ => ∀ z, ThunkRep nodes cs i z → x = z)
    (motive_3 := fun i x _ => ∀ z, InstanceRep nodes cs i z → x = z)
    (motive_4 := fun i x _ => ∀ z, FrameRep nodes cs i z → x = z)
    (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cs a b' → b = b')
    (motive_6 := fun a b _ => ∀ b', BindsRep nodes cs a b' → b = b')
    (motive_7 := fun a b _ => ∀ b', RowsRep nodes cs a b' → b = b')
    (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cs) a b' → b = b')
    (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cs) a b' → b = b')
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_num =>
    intro i r q h hv hq z hz
    cases hz <;> simp_all
  case k_amt =>
    intro i r m q n h hv hq hm z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hv' hq' hm' h'
    cases cell_eq h h'
    rw [← hq, ← hq', measRep_fun hm hm']
  case k_text =>
    intro i v ps h hp z hz
    cases hz <;> simp_all
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases cell_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_list =>
    intro i v ts h ht ih z hz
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
    intro i rows rl h hr ih z hz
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
    intro i d p args dl k al h hd hp ha ih z hz
    cases hz
    rename_i dl' k' al' hd' hp' ha' h'
    cases cell_eq h h'
    rw [natRep_fun hd hd', pathFun hp _ hp', ih _ ha']
  case k_frame =>
    intro i j bs o I bl ol h hj hb ho ihj ihb z hz
    cases hz
    rename_i I' bl' ol' hj' hb' ho' h'
    cases cell_eq h h'
    rw [ihj _ hj', ihb _ hb', optNatRep_fun ho ho']
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr z hz
    cases hz
    rename_i l' t' rest' hl' ht' hr'
    rw [natRep_fun hl hl', iht _ ht', ihr _ hr']
  case k_bindsNil =>
    intro z hz
    cases hz; rfl
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr z hz
    cases hz
    rename_i t' j' e' rest' ht' hj' he' hr'
    rw [iht _ ht', natRep_fun hj hj', exprFun he _ he', ihr _ hr']
  case k_rowsNil =>
    intro z hz
    cases hz; rfl
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr z hz
    cases hz
    rename_i I' ks' rest' hi' hk' hr'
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
