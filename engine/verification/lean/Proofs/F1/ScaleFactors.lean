module
public import Proofs.F1.ScalePower
public import Proofs.F1.Operands
public import Proofs.Steps.KeyedOrders

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- A factor at the exact heap index read by the product loop. -/
def FactorAt (nodes : List ir.program.Node) (h : eval.heap.Heap) (i : Usize) (s : Sc) : Prop :=
  ∃ v, ValueRep nodes h i.val v ∧ scaleFactor v = some s

theorem read_factor {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Usize} {s : Sc}
    (atIndex : FactorAt nodes h i s) :
    ∃ sc, eval.orders.sc_of h i = ok (some sc) ∧
      ScaleInput ⟨sc,alloc.vec.Vec.new _⟩ s := by
  obtain ⟨v,rep,scale⟩ := atIndex
  have viewed : scOf v = some s := by
    cases v with
    | num => simp [scaleFactor] at scale; exact congrArg some scale.2
    | radical => simp [scaleFactor] at scale; exact congrArg some scale.2.2
    | amt q m => cases m <;> simp [scaleFactor] at scale; exact congrArg some scale.2
    | _ => simp [scaleFactor] at scale
  obtain ⟨r,read,hr⟩ := spec_imp_exists (kd_sc_of_spec h i v nodes rep)
  rw [viewed] at hr
  obtain ⟨a,_,_,ha⟩ := scaleFactor_value scale
  cases r with
  | none => exact False.elim hr
  | some sc =>
    have data : sc.Valid ∧ sc.toIr = s := by
      cases ha <;> cases sc <;> simp only [KdOptSc,ScRep] at hr
      all_goals first | exact hr | exact ⟨hr.1, congrArg Sc.num hr.2⟩
    exact ⟨sc,read,⟨⟨⟨data.1,by simp [DimShape],fun _ => rfl⟩,by simp [DimBound]⟩,
      rfl,data.2,⟨a,ha⟩⟩⟩

private noncomputable def finishScale (n : Option math.rationals.Rational)
    (r : ScaleResult) : ScaleResult := do
  let a ← r
  match n with
  | none => pure a
  | some q => scaleOp .mul (.num (Rational.toQ q)) a

theorem scale_product_spec {nodes : List ir.program.Node} {h : eval.heap.Heap}
    {vs : Slice Usize} {exps : Slice I64} {xs : List Sc}
    {n : Option math.rationals.Rational}
    (factors : List.Forall₂ (FactorAt nodes h) vs.val xs)
    (lengths : vs.val.length = exps.val.length)
    (valid : ∀ q ∈ n, Rational.Valid q) :
    eval.units.scale_product h vs exps n ⦃ r =>
      ScaleAnswer r (scaleAmount (n.map Rational.toQ) xs (exps.val.map (·.val))) ⦄ := by
  let ks := exps.val.map (·.val)
  let target := scaleAmount (n.map Rational.toQ) xs ks
  have hl := factors.length_eq
  have hk : ks.length = xs.length := by simp [ks,← hl,lengths]
  obtain ⟨q,one,hq,vq⟩ := rationals_one_ok
  unfold eval.units.scale_product
  rw [one,bind_ok]
  step with scalar_input hq as ⟨start,hs⟩
  rw [vq] at hs
  unfold eval.units.scale_product_loop
  apply loop.spec_decr_nat
    (measure := fun (q : primitives.Operand × Usize) => xs.length - q.2.val)
    (inv := fun q => ∃ a, ScaleInput q.1 a ∧
      finishScale n (scaleProduct a ((xs.zip ks).drop q.2.val)) = target)
  · rintro ⟨acc,i⟩ ⟨a,ha,eq⟩
    simp only at ha eq ⊢
    unfold eval.units.scale_product_loop.body
    have hlen := Slice.len_val vs
    by_cases more : i.val < vs.val.length
    · have lt : i < Slice.len vs := by scalar_tac
      have hxs : i.val < xs.length := by omega
      obtain ⟨j,hj⟩ : ∃ j, vs.val[i.val]? = some j := ⟨_,List.getElem?_eq_getElem more⟩
      obtain ⟨k,hk'⟩ : ∃ k, exps.val[i.val]? = some k :=
        ⟨_,List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s,hx⟩ : ∃ s, xs[i.val]? = some s := ⟨_,List.getElem?_eq_getElem hxs⟩
      have hks : ks[i.val]? = some k.val := by simp [ks,hk']
      have hz : (xs.zip ks)[i.val]? = some (s,k.val) := by
        simp [List.getElem?_zip_eq_some,hx,hks]
      obtain ⟨hlt,hget⟩ := List.getElem?_eq_some_iff.mp hz
      rw [List.drop_eq_getElem_cons hlt,hget,scaleProduct] at eq
      obtain ⟨y,read,hy⟩ := read_factor (forall₂_getElem?' factors hj hx)
      have vi : Slice.index_usize vs i = ok j := by simp [Slice.index_usize,hj]
      have ki : Slice.index_usize exps i = ok k := by simp [Slice.index_usize,hk']
      simp only [lt,↓reduceIte,vi,read,bind_ok,core.option.Option.expect,ofOption,ki]
      step with scale_power_spec ha hy k as ⟨r,hr⟩
      cases ep : scalePower a s k.val with
      | error err =>
        rw [ep] at eq hr
        cases r with
        | Value => exact False.elim hr
        | Failed =>
          simp only [spec_ok]
          change ScaleAnswer _ target
          rw [← eq]
          exact hr
      | ok b =>
        rw [ep] at eq hr
        cases r with
        | Failed => exact False.elim hr
        | Value v =>
          simp only
          step as ⟨j',hj'⟩
          have ej : j'.val = i.val + 1 := by scalar_tac
          exact ⟨⟨b,hr,by rw [ej]; exact eq⟩,by omega⟩
    · have stop : ¬ i < Slice.len vs := by scalar_tac
      simp only [stop,↓reduceIte]
      rw [List.drop_eq_nil_of_le (by simp [hk]; omega),scaleProduct] at eq
      cases n with
      | none =>
        simp only [spec_ok]
        change ScaleAnswer _ target
        rw [← eq]
        exact ha
      | some r =>
        simp only [rational_clone_eq,bind_ok]
        step with scalar_input (valid r (by simp)) as ⟨u,hu⟩
        step with scale_binary hu ha .Mul (.inl rfl) as ⟨z,hz⟩
        change ScaleAnswer _ target
        rw [← eq]
        exact hz
  · refine ⟨_,hs,?_⟩
    cases n <;> rfl

end Lemma.Link.F1
