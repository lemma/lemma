module
public import Specification.Link.Plan

/-! Copies of the facts that an id of the table of expressions, and a representation of a type,
stand for one value (`Proofs/Steps/ListsFunBase.lean`, `ListsExprFun.lean`), so that the typer does
not depend on the proofs of the steps. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TMFun

open Lemma.Ir

theorem natRep_fun {u : Usize} {l l' : Nat} (h : NatRep u l) (h' : NatRep u l') : l = l' :=
  h.1.symm.trans h'.1

theorem intRep_fun {z : I64} {l l' : Int} (h : IntRep z l) (h' : IntRep z l') : l = l' :=
  h.1.symm.trans h'.1

theorem natRep_inj {u v : Usize} {l : Nat} (h : NatRep u l) (h' : NatRep v l) : u = v :=
  UScalar.eq_of_val_eq (h.1.trans h'.1.symm)

theorem setRep_fun {v : alloc.vec.Vec Usize} {s s' : Finset Nat} (h : SetRep v s)
    (h' : SetRep v s') : s = s' := h.2.2.trans h'.2.2.symm

theorem dimRep_fun {v : alloc.vec.Vec (Usize × I64)} {d d' : Dimension} (h : DimRep v d)
    (h' : DimRep v d') : d = d' :=
  Finsupp.ext fun m => by rw [h.2.2 m, h'.2.2 m]

theorem measRep_fun {m : ir.syntax.Meas} {n n' : Meas} (h : MeasRep m n) (h' : MeasRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [MeasRep]
  exact dimRep_fun h h'

theorem rangeOfRep_fun {m : ir.syntax.RangeOf} {n n' : RangeOf} (h : RangeOfRep m n)
    (h' : RangeOfRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [RangeOfRep]
  exact measRep_fun h h'

theorem partRep_fun {m : ir.syntax.Part} {n n' : Part} (h : PartRep m n) (h' : PartRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [PartRep]
  exact measRep_fun h h'

theorem keyPartRep_fun {m : ir.syntax.KeyPart} {n n' : KeyPart} (h : KeyPartRep m n)
    (h' : KeyPartRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [KeyPartRep]
  all_goals exact partRep_fun h h'

theorem elemRep_fun {m : ir.syntax.Elem} {n n' : Elem} (h : ElemRep m n) (h' : ElemRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [ElemRep]
  · exact measRep_fun h h'
  · exact rangeOfRep_fun h h'
  · exact setRep_fun h h'
  · exact natRep_fun h h'

theorem keyPartsRep_fun {ps : List ir.syntax.KeyPart} {qs qs' : List KeyPart}
    (h : List.Forall₂ KeyPartRep ps qs) (h' : List.Forall₂ KeyPartRep ps qs') : qs = qs' := by
  induction h generalizing qs' with
  | nil => cases h'; rfl
  | cons hp _ ih =>
    cases h' with
    | cons hp' hr' => rw [keyPartRep_fun hp hp', ih hr']

theorem tyRep_fun {m : ir.syntax.Ty} {n n' : Ty} (h : TyRep m n) (h' : TyRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [TyRep]
  · exact elemRep_fun h h'
  · exact elemRep_fun h h'
  · exact ⟨setRep_fun h.1 h'.1, keyPartsRep_fun h.2 h'.2⟩


theorem node_eq {nodes : List ir.program.Node} {i : Nat} {a b : ir.program.Node}
    (h : nodes[i]? = some a) (h' : nodes[i]? = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

theorem exprFun {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    ∀ y, ExprRep nodes i y → x = y := by
  refine ExprRep.rec
    (motive_1 := fun i x _ => ∀ y, ExprRep nodes i y → x = y)
    (motive_2 := fun a b _ => ∀ b', ArgsRep nodes a b' → b = b')
    (motive_3 := fun a b _ => ∀ b', FactorsRep nodes a b' → b = b')
    (motive_4 := fun a b _ => ∀ b', BranchesRep nodes a b' → b = b')
    (motive_5 := fun a b _ => ∀ b', List.Forall₂ (ExprRep nodes) a b' → b = b')
    ?k_boolean ?k_number ?k_text ?k_givenNone ?k_givenSome ?k_self ?k_name ?k_binder ?k_project ?k_apply ?k_unit ?k_prim ?k_range ?k_lower ?k_upper ?k_member ?k_and ?k_or ?k_choose ?k_violate ?k_list ?k_append ?k_map ?k_filter ?k_sort ?k_find ?k_any ?k_all ?k_sum ?k_product ?k_top ?k_first ?k_last ?k_unique ?k_index ?k_lookup ?k_sizeOf ?k_argsNil ?k_argsCons ?k_factorsNil ?k_factorsCons ?k_branchesNil ?k_branchesCons ?k_forallNil ?k_forallCons h
  case k_boolean =>
    intro i b h z hz
    cases hz <;> simp_all
  case k_number =>
    intro i r q h hv hq hs z hz
    cases hz <;> simp_all
  case k_text =>
    intro i v ps h hp z hz
    cases hz <;> simp_all
  case k_givenNone =>
    intro i u l h hl z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hl' h'
    cases node_eq h h'
    rw [natRep_fun hl hl']
  case k_givenSome =>
    intro i u j l e h hl he ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i e' hl' he' h'
    cases node_eq h h'
    rw [natRep_fun hl hl', ih _ he']
  case k_self =>
    intro i h z hz
    cases hz <;> simp_all
  case k_name =>
    intro i u l h hl z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hl' h'
    cases node_eq h h'
    rw [natRep_fun hl hl']
  case k_binder =>
    intro i u k h hk z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i hk' h'
    cases node_eq h h'
    rw [natRep_fun hk hk']
  case k_project =>
    intro i j u ds t e l s ty h he hl hs ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i e' l' s' ty' he' hl' hs' ht' h'
    cases node_eq h h'
    rw [ih _ he', natRep_fun hl hl', setRep_fun hs hs', tyRep_fun ht ht']
  case k_apply =>
    intro i d n args dl nl ars h hd hn ha ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i dl' nl' ars' hd' hn' ha' h'
    cases node_eq h h'
    rw [natRep_fun hd hd', natRep_fun hn hn', ih _ ha']
  case k_unit =>
    intro i fs fl h hf ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i fl' hf' h'
    cases node_eq h h'
    rw [ih _ hf']
  case k_prim =>
    intro i o v es h he ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i es' he' h'
    cases node_eq h h'
    rw [ih _ he']
  case k_range =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_member =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_append =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_map =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_filter =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_find =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_any =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_all =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_product =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_top =>
    intro i a b x y h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_lower =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_upper =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_first =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_last =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_unique =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_index =>
    intro i a x h hx ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' hx' h'
    cases node_eq h h'
    rw [ih _ hx']
  case k_and =>
    intro i v es h he ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i es' he' h'
    cases node_eq h h'
    rw [ih _ he']
  case k_or =>
    intro i v es h he ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i es' he' h'
    cases node_eq h h'
    rw [ih _ he']
  case k_choose =>
    intro i d bs t x bl ty h hd hb ht ihd ihb z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' bl' ty' hd' hb' ht' h'
    cases node_eq h h'
    rw [ihd _ hd', ihb _ hb', tyRep_fun ht ht']
  case k_violate =>
    intro i g v t gl es ty h hg he ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i gl' es' ty' hg' he' ht' h'
    cases node_eq h h'
    rw [natRep_fun hg hg', ih _ he', tyRep_fun ht ht']
  case k_list =>
    intro i v t es ty h he ht ih z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i es' ty' he' ht' h'
    cases node_eq h h'
    rw [ih _ he', elemRep_fun ht ht']
  case k_sort =>
    intro i a b x y d h hx hy ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' hx' hy' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy']
  case k_sum =>
    intro i a b x y t ty h hx hy ht ihx ihy z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' y' ty' hx' hy' ht' h'
    cases node_eq h h'
    rw [ihx _ hx', ihy _ hy', elemRep_fun ht ht']
  case k_lookup =>
    intro i t v x es h hx he ihx ihe z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i x' es' hx' he' h'
    cases node_eq h h'
    rw [ihx _ hx', ihe _ he']
  case k_sizeOf =>
    intro i m u ml ul h hm hu z hz
    cases hz
    all_goals try (simp_all; done)
    rename_i ml' ul' hm' hu' h'
    cases node_eq h h'
    rw [natRep_fun hm hm', natRep_fun hu hu']
  case k_argsNil =>
    intro z hz
    cases hz; rfl
  case k_argsCons =>
    intro a xs l e rest hl he hr ihe ihr z hz
    cases hz
    rename_i l' e' rest' hl' he' hr'
    rw [natRep_fun hl hl', ihe _ he', ihr _ hr']
  case k_factorsNil =>
    intro z hz
    cases hz; rfl
  case k_factorsCons =>
    intro f fs e m u zz rest he hm hu hz hr ihe ihr z hz'
    cases hz'
    rename_i e' m' u' z' rest' he' hm' hu' hz'' hr'
    rw [ihe _ he', natRep_fun hm hm', natRep_fun hu hu', intRep_fun hz hz'', ihr _ hr']
  case k_branchesNil =>
    intro z hz
    cases hz; rfl
  case k_branchesCons =>
    intro b bs c v rest hc hv hr ihc ihv ihr z hz
    cases hz
    rename_i c' v' rest' hc' hv' hr'
    rw [ihc _ hc', ihv _ hv', ihr _ hr']
  case k_forallNil =>
    intro z hz
    cases hz; rfl
  case k_forallCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 z hz
    cases hz
    rename_i b' l2' h1' h2'
    rw [ih1 _ h1', ih2 _ h2']


end Lemma.Link.TMFun
