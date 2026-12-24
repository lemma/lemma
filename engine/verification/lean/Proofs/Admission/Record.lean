module
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.SaturatingOps
public import Proofs.Admission.Evidence

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

theorem sat_one (n : U64) :
    (core.num.U64.saturating_add n 1#u64).val = min (n.val + 1) (2^64-1) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  rw [UScalar.val]
  have cap : UScalar.max .U64 = 2^64-1 := by simp [U64.max_eq]
  rw [cap,BitVec.toNat_ofNat,show UScalarTy.U64.numBits = 64 by decide,
    show (1#u64).val = 1 by decide,Nat.mod_eq_of_lt (by omega),min_comm]

variable {counts expressions : Slice U64} {expr : Usize} {root : Option Usize} {u v : Uses}

structure Recorded (u v : Uses) (counts expressions : Slice U64)
    (expr : Usize) (root : Option Usize) : Prop where
  members : v.members = u.members
  units : v.units = u.units
  ranks : v.ranks = u.ranks
  occurrences : v.invalid = none → u.invalid = none ∧
    ∃ n, expressions.val[expr.val]? = some n ∧
      v.occurrences.val = min (u.occurrences.val + n.val) (2^64 - 1)
  trees : match root with
    | none => v.trees.val = min (u.trees.val + 1) (2^64 - 1)
    | some j => ∃ k, counts.val[j.val]? = some k ∧
        v.trees.val = min (u.trees.val + k.val) (2^64 - 1)

theorem recorded (call : u.record counts expressions expr root = ok (true,v)) :
    Recorded u v counts expressions expr root := by
  unfold Uses.record at call
  obtain ⟨o,add,rest⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨total,invalid⟩,err,last⟩ := (bind_eq_ok ..).mp rest
  have good : invalid = none → u.invalid = none ∧
      ∃ n, expressions.val[expr.val]? = some n ∧
        total.val = min (u.occurrences.val + n.val) (2^64 - 1) := by
    have result := add_child_spec expressions u.occurrences expr
    rw [add,spec_ok] at result
    cases index : expressions.val[expr.val]? with
    | none =>
      simp only [index] at result
      subst o
      cases h : u.invalid <;> simp [h,core.option.Option.is_none,ok.injEq] at err <;>
        simp [← err.2]
    | some n =>
      simp only [index] at result
      obtain ⟨k,rfl,eq⟩ := result
      cases ok_injective err
      exact fun yes => ⟨yes,n,rfl,eq⟩
  cases root with
  | none =>
    simp only [lift,bind_ok] at last
    cases ok_injective last
    exact ⟨rfl,rfl,rfl,good,sat_one _⟩
  | some id =>
    obtain ⟨choice,add,done⟩ := (bind_eq_ok ..).mp last
    have result := add_child_spec counts u.trees id
    rw [add,spec_ok] at result
    cases get : counts.val[id.val]? with
    | none =>
      simp only [get] at result
      subst choice
      cases ok_injective done
    | some n =>
      simp only [get] at result
      obtain ⟨k,rfl,eq⟩ := result
      cases ok_injective done
      exact ⟨rfl,rfl,rfl,good,n,get,eq⟩

theorem Recorded.tree_size {nodes : List ir.annotations.AnnNode} {tree : Ann}
    (h : Recorded u v counts expressions expr root)
    (earlier : Prefix nodes counts.val)
    (rep : TreeRep nodes root tree) :
    v.trees.val = min (u.trees.val + tree.size) (2^64-1) := by
  have total := h.trees
  cases root with
  | none =>
    have eq : tree = default := rep
    subst tree
    have one : (default : Ann).size = 1 := by
      change Ann.size (.node 0 0 []) = 1
      rw [Ann.size]; rfl
    rwa [one]
  | some id =>
    obtain ⟨k,get,sum⟩ := total
    have atRoot : AnnTreeRep nodes id.val tree := rep
    have existsNode : ∃ n, nodes[id.val]? = some n := by
      cases atRoot with
      | node present => exact ⟨_,present⟩
    obtain ⟨n,node⟩ := existsNode
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    obtain ⟨x,found,count⟩ := (earlier _ lt n node).2.2 tree atRoot
    cases Option.some.inj (get.symm.trans found)
    omega

theorem Recorded.root_lt {j : Usize} (h : Recorded u v counts expressions expr (some j)) :
    j.val < counts.val.length := by
  obtain ⟨k,get,_⟩ := h.trees
  exact (List.getElem?_eq_some_iff.mp get).choose

end Lemma.Link.Admission
