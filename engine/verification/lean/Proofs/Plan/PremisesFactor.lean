module
public import Proofs.Plan.PremisesPerm
public import Proofs.Plan.PremisesRepFun

/-! `factor_size`: `Program.FactorSize`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- The measures and exponents of the factors of the unit that a node is. -/
def PremUnitPairs (nodes : List ir.program.Node) (e : Nat) : Option (List (Usize × I64)) :=
  match nodes[e]? with
  | some (.Unit fs) => some (fs.val.map fun f => (f.measure, f.exponent))
  | _ => none

/-- The second operand of the product of two that a node is. -/
def PremSecond (nodes : List ir.program.Node) (e : Nat) : Option Nat :=
  match nodes[e]? with
  | some (.Prim .Mul es) => if es.val.length = 2 then es.val[1]?.map (·.val) else none
  | _ => none

theorem PremFactorPairsLoop_spec (fs : alloc.vec.Vec ir.program.Factor) :
    plan.premises.factor_pairs_loop fs (alloc.vec.Vec.new (Usize × I64)) 0#usize ⦃ r =>
      r.val = fs.val.map (fun f => (f.measure, f.exponent)) ⦄ := by
  unfold plan.premises.factor_pairs_loop plan.premises.factor_pairs_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.val).map (fun f => (f.measure, f.exponent)))
  · rintro ⟨ps, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    by_cases hlt : i < alloc.vec.Vec.len fs
    · have hs : i.val < fs.val.length := hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨f, hf⟩
      have hlen : ps.val.length < Usize.max := by
        rw [h]; simp; have := fs.property; omega
      step as ⟨ps1, hps1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hps1, h, hi2, List.take_add_one, List.getElem?_eq_getElem hs, ← hf]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = fs.val.length := by
        have : ¬ i.val < fs.val.length := hlt
        omega
      rw [h, this, List.take_length]
  · simp

theorem PremFactorPairs_spec (rp : ir.program.Program) (e : Usize)
    (hb : ∃ n, rp.exprs.nodes.val[e.val]? = some n) :
    plan.premises.factor_pairs rp e ⦃ r =>
      (r.map (fun v => v.val)) = PremUnitPairs rp.exprs.nodes.val e.val ⦄ := by
  obtain ⟨n0, hn0⟩ := hb
  have hnb := (PremIndex_of_getElem? hn0).1
  unfold plan.premises.factor_pairs
  step as ⟨n, hn⟩
  have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
  subst hn'
  cases n with
  | Unit fs =>
    obtain ⟨ps, hps, hps2⟩ := Lemma.Proofs.spec_imp_exists (PremFactorPairsLoop_spec fs)
    simp only
    rw [hps]
    simp [PremUnitPairs, hn0, hps2]
  | _ => simp [PremUnitPairs, hn0]


theorem PremProductSecond_spec (rp : ir.program.Program) (e : Usize)
    (hb : ∃ n, rp.exprs.nodes.val[e.val]? = some n) :
    plan.premises.product_second rp e ⦃ r =>
      (r.map (fun v => v.val)) = PremSecond rp.exprs.nodes.val e.val ⦄ := by
  obtain ⟨n0, hn0⟩ := hb
  have hnb := (PremIndex_of_getElem? hn0).1
  unfold plan.premises.product_second
  step as ⟨n, hn⟩
  have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
  subst hn'
  cases n with
  | Prim o es =>
    cases o with
    | Mul =>
      simp only
      by_cases hl : es.len = 2#usize
      · have hl' : es.val.length = 2 := by
          have := congrArg UScalar.val hl; simpa [alloc.vec.Vec.len] using this
        simp only [hl, ↓reduceIte]
        have hs : (1#usize).val < es.length := by simp [alloc.vec.Vec.length, hl']
        step as ⟨s, hs'⟩
        simp [PremSecond, hn0, hl', hs']
      · have hl' : ¬ es.val.length = 2 := by
          intro h; apply hl; exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using h)
        simp [hl, PremSecond, hn0, hl']
    | _ => simp [PremSecond, hn0]
  | _ => simp [PremSecond, hn0]


/-- The pairs that `factor_size` compares with the factors of the measure. -/
def PremSizePairs (nodes : List ir.program.Node) (e : Nat) : Option (List (Usize × I64)) :=
  match PremSecond nodes e with
  | some s => PremUnitPairs nodes s
  | none => PremUnitPairs nodes e

theorem PremFactorSize_spec (rp : ir.program.Program)
    (hwf : ∀ i n, rp.exprs.nodes.val[i]? = some n → ∀ j ∈ nodeParts n, j < i)
    (fs : Slice (Usize × I64)) (e : Usize) (hb : ∃ n, rp.exprs.nodes.val[e.val]? = some n) :
    plan.premises.factor_size rp fs e ⦃ r =>
      r = true ↔ ∃ ps, PremSizePairs rp.exprs.nodes.val e.val = some ps ∧ ps.Perm fs.val ⦄ := by
  unfold plan.premises.factor_size
  step with PremFactorPairs_spec rp e hb as ⟨pairs, hpairs⟩
  step with PremProductSecond_spec rp e hb as ⟨o, ho⟩
  cases o with
  | none =>
    have hps : PremSecond rp.exprs.nodes.val e.val = none := by simpa using ho.symm
    cases pairs with
    | none =>
      simp [PremSizePairs, hps, ← hpairs]
    | some p =>
      have hp2 : PremSizePairs rp.exprs.nodes.val e.val = some p.val := by
        simp [PremSizePairs, hps, ← hpairs]
      step with PremPermutation_spec (alloc.vec.Vec.deref p) fs as ⟨b, hbb⟩
      rw [hbb, hp2]
      simp [alloc.vec.Vec.deref]
  | some s =>
    have hps : PremSecond rp.exprs.nodes.val e.val = some s.val := by simpa using ho.symm
    have hsb : ∃ n, rp.exprs.nodes.val[s.val]? = some n := by
      obtain ⟨n0, hn0⟩ := hb
      have hlt : ∀ j ∈ nodeParts n0, j < e.val := hwf e.val n0 hn0
      have hsn : s.val < rp.exprs.nodes.val.length := by
        unfold PremSecond at hps
        rw [hn0] at hps
        cases n0 with
        | Prim o es =>
          cases o <;> simp at hps
          have hl : es.val.length = 2 := by
            by_contra hh; simp [hh] at hps
          simp [hl] at hps
          have hmem : s.val ∈ nodeParts (ir.program.Node.Prim ir.syntax.Op.Mul es) := by
            simp [nodeParts, ids]
            exact ⟨es.val[1]'(by omega), List.getElem_mem _, hps⟩
          have := hlt _ hmem
          have := (PremIndex_of_getElem? hn0).1
          omega
        | _ => simp at hps
      exact ⟨_, List.getElem?_eq_getElem hsn⟩
    step with PremFactorPairs_spec rp s hsb as ⟨pairs1, hpairs1⟩
    cases pairs1 with
    | none =>
      simp only [spec_ok]
      simp [PremSizePairs, hps, ← hpairs1]
    | some p =>
      have hp2 : PremSizePairs rp.exprs.nodes.val e.val = some p.val := by
        simp [PremSizePairs, hps, ← hpairs1]
      step with PremPermutation_spec (alloc.vec.Vec.deref p) fs as ⟨b, hbb⟩
      rw [hbb, hp2]
      simp [alloc.vec.Vec.deref]


/-- The values of a measure and an exponent of the Rust. -/
def PremVal (p : Usize × I64) : Nat × Int := (p.1.val, p.2.val)

theorem PremVal_inj : Function.Injective PremVal := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [PremVal, Prod.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, IScalar.eq_of_val_eq h.2]

theorem PremFactors_pairs {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    fl.map (fun f => (f.2.1, f.2.2.2)) = (fs.map (fun f => (f.measure, f.exponent))).map PremVal := by
  induction fs generalizing fl with
  | nil => cases h; rfl
  | cons f rest ih =>
    cases h with
    | cons he hm hu hz hr =>
      simp only [List.map_cons, List.map_cons, PremVal]
      rw [ih hr, hm.1, hz.1]

theorem PremDeclRep {l : List (Usize × I64)} {m : List (Nat × Int)}
    (h : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2) l m) :
    m = l.map PremVal := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons, PremVal]
    rw [← ih]
    congr 1
    exact Prod.ext hr.1.1.symm hr.2.1.symm


theorem PremUnit_inv' {nodes : List ir.program.Node} {i : Nat} {fl : List (Expr × Nat × Nat × Int)}
    (h : ExprRep nodes i (.unit fl)) :
    ∃ fs : alloc.vec.Vec ir.program.Factor, nodes[i]? = some (ir.program.Node.Unit fs) ∧
      FactorsRep nodes fs.val fl := by
  cases h; simp_all

theorem PremPrim_inv' {nodes : List ir.program.Node} {i : Nat} {o : Op} {es : List Expr}
    (h : ExprRep nodes i (.prim o es)) :
    ∃ (o' : ir.syntax.Op) (v : alloc.vec.Vec Usize), nodes[i]? = some (ir.program.Node.Prim o' v) ∧
      opIr o' = o ∧ List.Forall₂ (ExprRep nodes) (ids v) es := by
  cases h; simp_all

theorem PremFactorSize_lean {nodes : List ir.program.Node}
    (fsR : Slice (Usize × I64)) (fsL : List (Nat × Int))
    (hfs : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fsR.val fsL) {e : Usize} {x : Expr} (he : ExprRep nodes e.val x) :
    (∃ ps, PremSizePairs nodes e.val = some ps ∧ ps.Perm fsR.val) ↔ Program.FactorSize fsL x := by
  have hfsL := PremDeclRep hfs
  have hE : ∀ (fs0 : alloc.vec.Vec ir.program.Factor) (fl : List (Expr × Nat × Nat × Int)),
      FactorsRep nodes fs0.val fl →
      ((fs0.val.map (fun f => (f.measure, f.exponent))).Perm fsR.val ↔
        (fl.map (fun f => (f.2.1, f.2.2.2))).Perm fsL) := by
    intro fs0 fl h
    rw [PremFactors_pairs h, hfsL]
    exact (List.map_perm_map_iff PremVal_inj).symm
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node he
  unfold Program.FactorSize
  cases n0 with
  | Unit fs0 =>
    obtain ⟨fl, hfl, rfl⟩ := PremInv_Unit he hn0
    have hsz : PremSizePairs nodes e.val = some (fs0.val.map (fun f => (f.measure, f.exponent))) := by
      simp [PremSizePairs, PremSecond, PremUnitPairs, hn0]
    rw [hsz]
    constructor
    · rintro ⟨ps, hps, hp⟩
      cases hps
      exact ⟨fl, (hE fs0 fl hfl).mp hp, Or.inl rfl⟩
    · rintro ⟨fs', hp, h | ⟨n, h⟩⟩
      · simp only [Expr.unit.injEq] at h
        subst h
        exact ⟨_, rfl, (hE fs0 fl hfl).mpr hp⟩
      · simp at h
  | Prim o es =>
    obtain ⟨es', hes', rfl⟩ := PremInv_Prim he hn0
    have hnone : ∀ (hso : PremSecond nodes e.val = none),
        PremSizePairs nodes e.val = none := by
      intro hso; simp [PremSizePairs, hso, PremUnitPairs, hn0]
    cases o with
    | Mul =>
      by_cases hl : es.val.length = 2
      · have hlen' : es'.length = 2 := by simpa [ids, hl] using hes'.length_eq.symm
        obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, es' = [x0, x1] := by
          match es', hlen' with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        have hs1 : es.val[1]? = some es.val[1] := List.getElem?_eq_getElem (by omega)
        obtain ⟨a1, ha1, hx1⟩ := Lemma.Machine.scan_forall₂_get? hes' 1 x1 (by simp)
        have ha1' : a1 = (es.val[1]).val := by
          simp [ids, hs1] at ha1; exact ha1.symm
        subst ha1'
        have hsec : PremSecond nodes e.val = some (es.val[1]).val := by
          simp [PremSecond, hn0, hl]
        have hsz : PremSizePairs nodes e.val = PremUnitPairs nodes (es.val[1]).val := by
          simp [PremSizePairs, hsec]
        rw [hsz]
        obtain ⟨n1, hn1⟩ := Lemma.Link.ExprRep.node hx1
        cases n1 with
        | Unit fs1 =>
          obtain ⟨fl1, hfl1, rfl⟩ := PremInv_Unit hx1 hn1
          have hup : PremUnitPairs nodes (es.val[1]).val =
              some (fs1.val.map (fun f => (f.measure, f.exponent))) := by
            simp [PremUnitPairs, hn1]
          rw [hup]
          constructor
          · rintro ⟨ps, hps, hp⟩
            cases hps
            exact ⟨fl1, (hE fs1 fl1 hfl1).mp hp, Or.inr ⟨x0, by simp [opIr]⟩⟩
          · rintro ⟨fs', hp, h | ⟨n, h⟩⟩
            · simp at h
            · simp only [opIr, Expr.prim.injEq, List.cons.injEq, Expr.unit.injEq, and_true,
                true_and] at h
              obtain ⟨_, hfs⟩ := h
              subst hfs
              exact ⟨_, rfl, (hE fs1 fl1 hfl1).mpr hp⟩
        | _ =>
          have hup : PremUnitPairs nodes (es.val[1]).val = none := by simp [PremUnitPairs, hn1]
          rw [hup]
          constructor
          · rintro ⟨ps, hps, _⟩; simp at hps
          · rintro ⟨fs', _, h | ⟨n, h⟩⟩
            · simp at h
            · simp only [opIr, Expr.prim.injEq, List.cons.injEq, and_true,
                true_and] at h
              obtain ⟨_, hfs⟩ := h
              rw [hfs] at hx1
              obtain ⟨fs1, h1, _⟩ := PremUnit_inv' hx1
              rw [hn1] at h1
              simp at h1
      · have hsec : PremSecond nodes e.val = none := by simp [PremSecond, hn0, hl]
        rw [hnone hsec]
        constructor
        · rintro ⟨ps, hps, _⟩; simp at hps
        · rintro ⟨fs', _, h | ⟨n, h⟩⟩
          · simp at h
          · simp only [opIr, Expr.prim.injEq, true_and] at h
            have hlen := hes'.length_eq
            rw [h] at hlen
            simp [ids] at hlen
            exact absurd hlen hl
    | _ =>
      have hsec : PremSecond nodes e.val = none := by simp [PremSecond, hn0]
      rw [hnone hsec]
      constructor
      · rintro ⟨ps, hps, _⟩; simp at hps
      · rintro ⟨fs', _, h | ⟨n, h⟩⟩ <;> simp [opIr] at h
  | _ =>
    have hsec : PremSecond nodes e.val = none := by simp [PremSecond, hn0]
    have hup : PremSizePairs nodes e.val = none := by simp [PremSizePairs, hsec, PremUnitPairs, hn0]
    rw [hup]
    constructor
    · rintro ⟨ps, hps, _⟩; simp at hps
    · rintro ⟨fs', _, h | ⟨n, h⟩⟩
      · rw [h] at he
        obtain ⟨fs1, h1, _⟩ := PremUnit_inv' he
        rw [hn0] at h1; simp at h1
      · rw [h] at he
        obtain ⟨o', v, h1, _⟩ := PremPrim_inv' he
        rw [hn0] at h1; simp at h1

end Lemma.Link
