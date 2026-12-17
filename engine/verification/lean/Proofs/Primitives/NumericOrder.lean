module
public import Proofs.Math.RadicalDifference
public import Proofs.Primitives.Decode
public import Proofs.Steps.KeyedOverlap

@[expose] public section
open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.RadicalOrder

theorem single_rep {d : ℚ} {q : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Quadratic.Rep q a) :
    ∃ r, math.radical_order.single q = ok r ∧
      Biquadratic.Rep r (⟨a,.rational 0⟩ : Ir.Biquadratic d 0) := by
  obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
  obtain ⟨k,hk,vk⟩ := Quadratic.rational_ok vz h
  rw [ez] at vk
  refine ⟨⟨q,k,z⟩, ?_, vz, le_rfl, ez, h, vk⟩
  simp only [math.radical_order.single, Quadratic.copy_ok, hz, hk, bind_ok]

theorem as_pair_value {s : primitives.Sc} (hv : s.Valid) (hn : s.IsNum) :
    ∃ d e, ∃ a : Ir.Biquadratic d e, ∃ r, primitives.as_pair s = ok (some r) ∧
      Biquadratic.Rep r a ∧ scalarKey s.toIr = .number a.value := by
  cases s with
  | Num n =>
    obtain ⟨z,hz,vz,ez⟩ := rationals_zero_ok
    have h : Quadratic.Rep ⟨n,z,z⟩ (Ir.Quadratic.rational (d := 0) (Rational.toQ n)) :=
      ⟨vz, le_rfl, ez, hv, rfl, vz, ez⟩
    obtain ⟨r, hr, vr⟩ := single_rep h
    refine ⟨_,_,_,r,?_,vr,?_⟩
    · simp only [primitives.as_pair, rational_clone_eq, hz, hr, bind_ok]
    simp [primitives.Sc.toIr,scalarKey,Ir.Biquadratic.value]
  | Radical q =>
    obtain ⟨c,k,d,hd⟩ := hv
    have h : Quadratic.Rep q (q.decode (Rational.toQ q.radicand)) :=
      ⟨d,hd,rfl,c,rfl,k,rfl⟩
    obtain ⟨r, hr, vr⟩ := single_rep h
    refine ⟨_,_,_,r,?_,vr,?_⟩
    · simp only [primitives.as_pair, hr, bind_ok]
    simp [primitives.Sc.toIr,scalarKey,Ir.Radical.value,Ir.Biquadratic.value]
  | Pair q =>
    obtain ⟨⟨c,k,d,hd⟩,⟨u,v,f,hf⟩,eq,e,he⟩ := hv
    refine ⟨Rational.toQ q.constant.radicand,Rational.toQ q.radicand,
      ⟨q.constant.decode _,q.coefficient.decode _⟩,q,?_,
      ⟨e,he,rfl,⟨d,hd,rfl,c,rfl,k,rfl⟩,
        ⟨f,by rwa [eq],by rw [eq],u,rfl,v,rfl⟩⟩,rfl⟩
    simp only [primitives.as_pair,math.biquadratic.Biquadratic.Insts.CoreCloneClone.clone,
      Quadratic.copy_ok,rational_clone_eq,bind_ok]
  | _ => cases hn

theorem numeric_difference {x y : primitives.Sc} (vx : x.Valid) (nx : x.IsNum)
    (vy : y.Valid) (ny : y.IsNum) :
    ∃ a b w, scalarKey x.toIr = .number a ∧ scalarKey y.toIr = .number b ∧
      four w = a - b ∧ Correct (math.radical_order.sign w) (four w) ∧
      primitives.numeric_order x y =
        (do let s ← math.radical_order.sign w; ok (some s)) := by
  obtain ⟨_,_,a,r,hr,vr,ea⟩ := as_pair_value vx nx
  obtain ⟨_,_,b,t,ht,vt,eb⟩ := as_pair_value vy ny
  obtain ⟨w,hw,ew,hc⟩ := compare_difference vr vt
  exact ⟨a.value,b.value,w,ea,eb,ew,hc,by simp only [primitives.numeric_order, hr, ht, hw, bind_ok]⟩

theorem numeric_order {x y : primitives.Sc} (vx : x.Valid) (nx : x.IsNum)
    (vy : y.Valid) (ny : y.IsNum) :
    ∃ a b o, scalarKey x.toIr = .number a ∧ scalarKey y.toIr = .number b ∧
      primitives.numeric_order x y = ok (some o) ∧ OrderOf a b o := by
  obtain ⟨a,b,w,ea,eb,ew,⟨o,ho,order⟩,call⟩ := numeric_difference vx nx vy ny
  refine ⟨a,b,o,ea,eb,by rw [call,ho,bind_ok],?_⟩
  rw [ew] at order
  cases o <;> simp only [OrderOf] at order ⊢ <;> linarith

theorem scalar_order {x y : primitives.Sc} (vx : x.Valid) (nx : x.IsNum)
    (vy : y.Valid) (ny : y.IsNum) :
    ∃ a b o, scalarKey x.toIr = .number a ∧ scalarKey y.toIr = .number b ∧
      eval.orders.sc_cmp x y = ok (some o) ∧ OrderOf a b o := by
  obtain ⟨a,b,o,ea,eb,call,order⟩ := numeric_order vx nx vy ny
  refine ⟨a,b,o,ea,eb,?_,order⟩
  cases x <;> cases y <;> try contradiction
  all_goals try exact call
  case Num.Num x y =>
    obtain ⟨r,hr,ro⟩ := rationals_compare_ok vx vy
    simp only [primitives.Sc.toIr,scalarKey,ScalarKey.number.injEq] at ea eb
    subst a b
    have eq : r = o := by
      cases r <;> cases o <;> simp only [OrderOf] at ro order <;>
        first | rfl | norm_cast at order; exact absurd ro (by order)
    rw [eq] at hr
    simp only [eval.orders.sc_cmp,hr,bind_ok]

theorem scalar_equal {x y : primitives.Sc} (vx : x.Valid) (nx : x.IsNum)
    (vy : y.Valid) (ny : y.IsNum) :
    eval.orders.sc_cmp x y = ok (some .Equal) ↔ scalarKey x.toIr = scalarKey y.toIr := by
  obtain ⟨a,b,o,ea,eb,call,order⟩ := scalar_order vx nx vy ny
  rw [call,ea,eb]
  cases o <;> simp only [OrderOf] at order <;> simp [order,ne_of_lt,ne_of_gt]

end Lemma.Link.RadicalOrder
