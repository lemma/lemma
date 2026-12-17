module
public import Specification.Ir.NumericGraph
public import Proofs.Math.Logarithm
public import Proofs.Math.NumericView
public import Proofs.Steps.KeyedOverlap

/-! Prefix preservation and exact inverse operations on shared numeric nodes. -/

@[expose] public section

namespace Lemma.Ir.NumericGraph

variable {g : Graph} {vs ws : List ℝ} {i j : Nat} {x y : ℝ} {op : Op}

theorem empty : Denotes [] [] := ⟨rfl, by simp⟩

theorem Denotes.unique (h : Denotes g vs) (k : Denotes g ws) : vs = ws := by
  apply List.ext_getElem?
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < g.length
    · have eq : vs.take i = ws.take i := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_take, List.getElem?_take]
        split
        · exact ih j (by assumption)
        · rfl
      have atI := List.getElem?_eq_getElem hi
      rw [← h.atNode _ _ atI, ← k.atNode _ _ atI, eq]
    · rw [List.getElem?_eq_none (by rw [h.length]; omega),
          List.getElem?_eq_none (by rw [k.length]; omega)]

theorem Denotes.push (h : Denotes g vs) {n : Node} (ok : n.eval vs = some x) :
    Denotes (g ++ [n]) (vs ++ [x]) := by
  refine ⟨by simp [h.length], ?_⟩
  intro i node pos
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  simp only [List.length_append, List.length_cons, List.length_nil] at bound
  by_cases hi : i < g.length
  · have hv : i < vs.length := by rwa [h.length]
    rw [List.getElem?_append_left hi] at pos
    rw [List.take_append_of_le_length hv.le, List.getElem?_append_left hv]
    exact h.atNode _ _ pos
  · have : i = g.length := by omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at pos
    cases Option.some.inj pos
    rw [← h.length, List.take_append_of_le_length le_rfl, List.take_length,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    exact ok

/-- Recover the actual operand, including after any number of further writes. -/
theorem Denotes.unary_read (h : Denotes g vs) (pos : g[i]? = some (.unary op j))
    (result : vs[i]? = some y) :
    j < i ∧ ∃ x, vs[j]? = some x ∧ unary op x = some y := by
  have val := h.atNode _ _ pos
  rw [result, Node.eval] at val
  obtain ⟨x,hx,eq⟩ := Option.bind_eq_some_iff.mp val
  rw [List.getElem?_take] at hx
  split at hx
  · exact ⟨by assumption,x,hx,eq⟩
  · contradiction

theorem inverse_sound (h : Denotes g vs) (atI : vs[i]? = some x)
    (reuse : inverse g op i = some j) : j < i ∧ unary op x = vs[j]? := by
  unfold inverse at reuse
  split at reuse
  next pos =>
    cases Option.some.inj reuse
    obtain ⟨lt,q,hq,eq⟩ := h.unary_read pos atI
    rw [unary] at eq
    split at eq
    next positive =>
      cases Option.some.inj eq
      exact ⟨lt,by rw [unary,Real.exp_log positive,hq]⟩
    next => contradiction
  next pos =>
    cases Option.some.inj reuse
    obtain ⟨lt,q,hq,eq⟩ := h.unary_read pos atI
    rw [unary] at eq
    cases Option.some.inj eq
    exact ⟨lt,by rw [unary,ite_eq_left (Real.exp_pos q),Real.log_exp,hq]⟩
  next => contradiction

/-- A successful unary application preserves all previous handles and needs
at most one fresh slot, regardless of the size of the operand graph. -/
theorem applyUnary_sound (h : Denotes g vs) (child : vs[i]? = some x)
    (ok : unary op x = some y) :
    let next := (applyUnary g op i).1
    let k := (applyUnary g op i).2
    ∃ ys, Denotes next ys ∧ ys[k]? = some y ∧
      (∀ j, j < g.length → ys[j]? = vs[j]?) ∧ next.length ≤ g.length + 1 := by
  dsimp only [applyUnary]
  split
  next j reuse =>
    have eq := (inverse_sound h child reuse).2
    exact ⟨vs,h,eq.symm.trans ok,fun _ _ => rfl, Nat.le_succ _⟩
  next =>
    have step : (Node.unary op i).eval vs = some y := by simp [Node.eval,child,ok]
    refine ⟨vs ++ [y],h.push step,?_,?_,by simp⟩
    · rw [← h.length, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · intro j hj
      exact List.getElem?_append_left (by rwa [h.length])

theorem exp_log (h : Denotes g vs) (pos : g[i]? = some (.unary .log j)) :
    applyUnary g .exp i = (g,j) ∧ ∃ x, vs[j]? = some x ∧ 0 < x ∧
      vs[i]? = some (Real.log x) ∧ Real.exp (Real.log x) = x := by
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← h.length] at bound
  obtain ⟨_,x,hx,eq⟩ := h.unary_read pos (List.getElem?_eq_getElem bound)
  rw [unary] at eq
  split at eq
  next positive =>
    exact ⟨by simp [applyUnary,inverse,pos],x,hx,positive,
      (List.getElem?_eq_getElem bound).trans eq.symm,Real.exp_log positive⟩
  next => contradiction

theorem log_exp (h : Denotes g vs) (pos : g[i]? = some (.unary .exp j)) :
    applyUnary g .log i = (g,j) ∧ ∃ x, vs[j]? = some x ∧
      vs[i]? = some (Real.exp x) ∧ Real.log (Real.exp x) = x := by
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← h.length] at bound
  obtain ⟨_,x,hx,eq⟩ := h.unary_read pos (List.getElem?_eq_getElem bound)
  rw [unary] at eq
  exact ⟨by simp [applyUnary,inverse,pos],x,hx,
    (List.getElem?_eq_getElem bound).trans eq.symm,Real.log_exp x⟩

theorem Bounds.order_sound {a b : Bounds} (ha : a.enclose x) (hb : b.enclose y)
    {o : Ordering} (decided : a.order b = .ok o) : compare x y = o := by
  unfold order at decided
  split at decided
  next lt =>
    cases decided
    exact compare_lt_iff_lt.mpr (ha.2.trans_lt ((Rat.cast_lt.mpr lt).trans_le hb.1))
  next =>
    split at decided
    next gt =>
      cases decided
      exact compare_gt_iff_gt.mpr (hb.2.trans_lt ((Rat.cast_lt.mpr gt).trans_le ha.1))
    next =>
      split at decided
      next eq =>
        cases decided
        have hxy : x = y := le_antisymm
          (ha.2.trans (eq.2 ▸ hb.1)) (hb.2.trans (eq.1 ▸ ha.1))
        simp [hxy]
      next => contradiction

theorem Bounds.preview {a : Bounds} {n : ℤ} (ha : a.enclose x)
    (cert : a.certifies n) : rounded x = (n : ℚ) / 10 ^ 28 := by
  have lower := (Rat.cast_le (K := ℝ)).mpr cert.1
  have upper := (Rat.cast_lt (K := ℝ)).mpr cert.2
  push_cast at lower upper
  have step : (0 : ℝ) ≤ 10 ^ 28 := by norm_num
  have unique : round (x * 10 ^ 28) = n := round_eq_iff.mpr
    ⟨lower.trans (mul_le_mul_of_nonneg_right ha.1 step),
      (mul_le_mul_of_nonneg_right ha.2 step).trans_lt upper⟩
  rw [rounded,unique]

theorem power_agrees {q r : ℚ} (fit : Fits r) (dom : InDomain .pow q r)
    (zero : ¬ (q = 0 ∧ r < 0)) :
    (Node.power 0 r).eval [q] = some (realPower q r) := by
  change ¬ (q < 0 ∧ Even r.den) at dom
  simp [Node.eval,fit,dom,zero,realPower]

theorem log_domain {q : ℚ} :
    unary .log q = some (realOf .log q 0) ↔ InDomain .log q 0 := by
  simp [unary,realOf,InDomain]

theorem log_rejected (h : Denotes g vs) (child : vs[j]? = some x) (bad : x ≤ 0) :
    g[i]? ≠ some (.unary .log j) := by
  intro pos
  obtain ⟨_,q,hq,positive,_,_⟩ := exp_log h pos
  cases Option.some.inj (child.symm.trans hq)
  exact (not_lt.mpr bad) positive

/-- Two distinct inputs can share the same decimal logarithm. Both inverse
operations select their own original slot even in the same execution. -/
theorem separate_inputs {a b : ℚ} (fa : Fits a) (fb : Fits b)
    (ha : 1 < a) (hb : 1 < b) (hi : a ≤ 1 + 1 / 10 ^ 30)
    (hj : b ≤ 1 + 1 / 10 ^ 30) (different : a ≠ b) :
    let nodes : Graph := [.fraction a,.unary .log 0,.fraction b,.unary .log 2]
    let values : List ℝ := [a,Real.log a,b,Real.log b]
    Denotes nodes values ∧
    Op.apply Lemma.Proofs.δRust .log [.num a] = Op.apply Lemma.Proofs.δRust .log [.num b] ∧
    applyUnary nodes .exp 1 = (nodes,0) ∧ applyUnary nodes .exp 3 = (nodes,2) ∧
    values[0]? ≠ values[2]? := by
  have pa : 0 < (a : ℝ) := by exact_mod_cast zero_lt_one.trans ha
  have pb : 0 < (b : ℝ) := by exact_mod_cast zero_lt_one.trans hb
  have s1 := empty.push (n := .fraction a) (x := a) (by simp [Node.eval,fa])
  have s2 := s1.push (n := .unary .log 0) (x := Real.log a) (by simp [Node.eval,unary,pa])
  have s3 := s2.push (n := .fraction b) (x := b) (by simp [Node.eval,fb])
  have s4 := s3.push (n := .unary .log 2) (x := Real.log b) (by simp [Node.eval,unary,pb])
  refine ⟨s4,?_,rfl,rfl,?_⟩
  · rw [Lemma.Proofs.Logarithm.preview_zero Lemma.Proofs.faithful_δRust ha hi,
      Lemma.Proofs.Logarithm.preview_zero Lemma.Proofs.faithful_δRust hb hj]
  · simpa using different

theorem leaf_agrees {v : Value} {e : Elem} {k : Kind} (typed : v.OfElem e)
    (numeric : e.kind? = some k) :
    ∃ n r, leaf v = some (k,n) ∧ v.magnitude = some r ∧
      ∀ vs, n.eval vs = some r := by
  cases e <;> simp [Elem.kind?] at numeric
  case number =>
    subst k
    rcases ofElem_number.mp typed with ⟨q,rfl,hq⟩ | ⟨a,rfl,ha⟩
    · exact ⟨.fraction q,q,rfl,rfl,fun _ => by simp [Node.eval,hq]⟩
    · exact ⟨.radical a,a.value,rfl,rfl,fun _ => by simp [Node.eval,ha]⟩
  case measure m =>
    rcases ofElem_measure.mp typed with ⟨q,rfl,hq⟩ | ⟨a,d,rfl,rfl,ha⟩
    · cases m <;> simp at numeric <;> subst k <;>
        exact ⟨.fraction q,q,rfl,rfl,fun _ => by simp [Node.eval,hq]⟩
    · simp at numeric
      subst k
      exact ⟨.radical a,a.value,rfl,rfl,fun _ => by simp [Node.eval,ha]⟩

theorem Denotes.earlier (h : Denotes g vs) {n : Node}
    (pos : g[i]? = some n) (child : j ∈ n.children) : j < i := by
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← h.length] at bound
  have ok := (h.atNode i n pos).trans (List.getElem?_eq_getElem bound)
  by_contra tooLate
  have missing : (vs.take i)[j]? = none := by simp [tooLate]
  cases n <;> simp [Node.children] at child
  case unary => subst j; simp [Node.eval,missing] at ok
  case power => subst j; simp [Node.eval,missing] at ok
  case binary op left right =>
    rcases child with rfl | rfl
    · simp [Node.eval,missing] at ok
    · cases hv : (vs.take i)[left]? <;> simp [Node.eval,hv,missing] at ok

theorem edge_bound (g : Graph) : (g.map (fun n => n.children.length)).sum ≤ 2 * g.length := by
  induction g with
  | nil => simp
  | cons n rest ih =>
    have bound : n.children.length ≤ 2 := by cases n <;> simp [Node.children]
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Every certified comparison agrees with the existing numeric key order, even
when one endpoint is a fraction and the other is a radical. -/
theorem order_agrees {v w : Value} {e : Elem} {a b : Bounds} {o : Ordering}
    (hv : v.OfElem e) (hw : w.OfElem e) (vx : v.magnitude = some x)
    (wy : w.magnitude = some y) (ha : a.enclose x) (hb : b.enclose y)
    (ok : a.order b = .ok o) : opCmp v w = some o := by
  rw [← Bounds.order_sound ha hb ok]
  have scalar : e = .number ∨ ∃ m, e = .measure m := by
    cases e <;> simp <;> cases v <;> simp [Value.OfElem,Value.magnitude,Value.countMagnitude] at hv vx
  rcases scalar with rfl | ⟨m,rfl⟩
  · rcases ofElem_number.mp hv with ⟨q,rfl,-⟩ | ⟨u,rfl,-⟩ <;>
      rcases ofElem_number.mp hw with ⟨r,rfl,-⟩ | ⟨v,rfl,-⟩ <;>
      simp [Value.magnitude,Value.countMagnitude] at vx wy <;>
      simp [opCmp,scOf,view,Sc.cmp,Lemma.Proofs.num_cmp_real,← vx,← wy]
  · cases m with
    | ratio =>
      obtain ⟨q,rfl,-⟩ := ofElem_ratio.mp hv
      obtain ⟨r,rfl,-⟩ := ofElem_ratio.mp hw
      simp [Value.magnitude] at vx wy
      simp [opCmp,scOf,view,Sc.cmp,Lemma.Proofs.num_cmp_real,← vx,← wy]
    | dimension d =>
      rcases ofElem_measure.mp hv with ⟨q,rfl,-⟩ | ⟨u,_,_,rfl,-⟩ <;>
        rcases ofElem_measure.mp hw with ⟨r,rfl,-⟩ | ⟨v,_,_,rfl,-⟩ <;>
        simp [Value.magnitude,Value.countMagnitude] at vx wy <;>
        simp [opCmp,scOf,view,Sc.cmp,Lemma.Proofs.num_cmp_real,← vx,← wy]

/-- Shared subexpressions occupy one child slot even when both operands refer to
it. Each further doubling costs one node and two edges. -/
theorem doubling (h : Denotes g vs) (child : vs[i]? = some x) (count : Nat) :
    ∃ (tail : Graph) (more : List ℝ) (root : Nat),
      Denotes (g ++ tail) (vs ++ more) ∧ tail.length = count ∧
      (tail.map (fun n => n.children.length)).sum = 2 * count ∧
      (vs ++ more)[root]? = some (2 ^ count * x) := by
  induction count with
  | zero => exact ⟨[],[],i,by simp [h,child]⟩
  | succ k ih =>
    obtain ⟨tail,more,r,ok,len,edges,value⟩ := ih
    let n := Node.binary .add r r
    have next : n.eval (vs ++ more) = some (2 ^ (k + 1) * x) := by
      simp [n,Node.eval,value,binary]
      ring
    refine ⟨tail ++ [n],more ++ [2 ^ (k + 1) * x],(vs ++ more).length,?_,?_,?_,?_⟩
    · rw [← List.append_assoc,← List.append_assoc]
      exact ok.push next
    · simp [len]
    · rw [List.map_append,List.sum_append,edges,Nat.mul_succ]
      rfl
    · rw [← List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl

/-- A nontrivial overlap cannot decide equality, even if both endpoints match. -/
theorem Bounds.undecided {a b : Bounds} (left : a.lower < b.upper)
    (right : b.lower < a.upper) : a.order b = .error .precisionNotEnough := by
  simp [order,not_lt.mpr left.le,not_lt.mpr right.le,left.ne]

/-- Appending to the heap cannot change any earlier numeric meaning, even
when the same value has another representation in a later slot. -/
theorem Denotes.extension {tail : Graph} (h : Denotes g vs)
    (later : Denotes (g ++ tail) ws) : ws.take g.length = vs := by
  apply Denotes.unique _ h
  have room : g.length ≤ ws.length := by simp [later.length]
  refine ⟨by simp [List.length_take,room], ?_⟩
  intro i n pos
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  have after : (g ++ tail)[i]? = some n := by rwa [List.getElem?_append_left lt]
  rw [List.take_take,min_eq_left lt.le,List.getElem?_take_of_lt lt]
  exact later.atNode i n after

/-- A structural intern hit can replace a fresh write. The full node must
match, including all ordered children and the exponent of a power. -/
theorem Denotes.hit (h : Denotes g vs) {n : Node} (pos : g[i]? = some n) :
    n.eval vs = vs[i]? := by
  rw [← h.atNode i n pos]
  have agrees (k : Nat) (child : k ∈ n.children) :
      (vs.take i)[k]? = vs[k]? := List.getElem?_take_of_lt (h.earlier pos child)
  cases n with
  | fraction | radical => rfl
  | unary op j => simp only [Node.eval,agrees j (by simp [Node.children])]
  | binary op j k =>
    simp only [Node.eval,agrees j (by simp [Node.children]),agrees k (by simp [Node.children])]
  | power j q => simp only [Node.eval,agrees j (by simp [Node.children])]

theorem Denotes.identical (h : Denotes g vs) {n : Node}
    (a : g[i]? = some n) (b : g[j]? = some n) : vs[i]? = vs[j]? :=
  (h.hit a).symm.trans (h.hit b)

end Lemma.Ir.NumericGraph
