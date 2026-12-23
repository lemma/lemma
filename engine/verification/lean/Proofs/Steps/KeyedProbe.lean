module
public import Proofs.Steps.KeyedShape
public import Proofs.Steps.StepStrict

/-! Indexed lookup compares the stored parts with borrowed IDs. The
membership operation and scalar comparison implement the same relation
on those IDs as on the scalars of the query. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Merge

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem scalar_ids {vs : List Usize} {xs : List Value} {sl : List Sc}
    (values : List.Forall₂ (ValueRep nodes heap) (vs.map (·.val)) xs)
    (scalars : List.Forall₂ (fun x s => scOf x = some s) xs sl) :
    List.Forall₂ (ScalarAt nodes heap) vs sl := by
  induction vs generalizing xs sl with
  | nil => cases values; cases scalars; exact .nil
  | cons i vs ih =>
    cases values with
    | cons h t =>
      cases scalars with
      | cons s rest => exact .cons ⟨_,h,s⟩ (ih t rest)

private theorem matches_point {x v : Value} {s : Sc}
    (point : ∀ a b, v ≠ .range a b) (hx : scOf x = some s) :
    opCmp v x = some .eq ↔ partMatches v s := by
  have eq : partMatches v s ↔ scOf v = some s := by
    cases v <;> first | exact Iff.rfl | exact (point _ _ rfl).elim
  rw [eq]
  cases h : scOf v <;> simp [opCmp,h,hx,kd_sc_cmp_eq]

private theorem matches_range {x lo hi : Value} {s : Sc} {result : Option Bool}
    (hx : scOf x = some s)
    (test : memberOut [x,.range lo hi] = result.map (fun b => .val (.bool b))) :
    result = some true ↔ partMatches (.range lo hi) s := by
  cases a : scOf lo <;> cases b : scOf hi <;>
    simp [memberOut,opCmp,a,b,hx,partMatches] at test ⊢
  all_goals try (cases result <;> simp_all; done)
  rename_i l r
  cases i : l.cmp s <;> cases j : s.cmp r <;>
    cases result <;> simp_all
  rename_i o p q
  cases o <;> cases p <;> cases q <;> simp_all

theorem scalar_keys_iff {xs : List Value} :
    (∃ sl, xs.mapM scOf = some sl) ↔ ∀ x ∈ xs, ∃ s, scOf x = some s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,List.forall_mem_cons,← ih]
    cases h : scOf x <;> cases t : xs.mapM scOf <;> simp

theorem scalar_keys_spec (keys : Slice Usize) (xs : List Value)
    (vals : List.Forall₂ (ValueRep nodes heap) (keys.val.map (·.val)) xs) :
    eval.keyed.scalar_keys heap keys ⦃ r => r = true ↔ ∃ sl, xs.mapM scOf = some sl ⦄ := by
  have len : xs.length = keys.val.length := by simpa using vals.length_eq.symm
  simp only [scalar_keys_iff, List.forall_mem_iff_getElem]
  unfold eval.keyed.scalar_keys eval.keyed.scalar_keys_loop
  apply loop.spec_decr_nat
    (measure := fun (i : Usize) => keys.val.length - i.val)
    (inv := fun i => i.val ≤ keys.val.length ∧
      ∀ j, (hj : j < i.val) → ∀ h : j < xs.length, ∃ s, scOf xs[j] = some s)
  · rintro i ⟨le,prev⟩
    unfold eval.keyed.scalar_keys_loop.body
    simp only
    split_ifs with h
    · have lt : i.val < keys.val.length := by simpa [Slice.len_val] using h
      step as ⟨x,hx⟩
      have rep : ValueRep nodes heap x.val xs[i.val] := by
        obtain ⟨_, a⟩ := kd_forall₂_getElem vals (j := i.val) (by simpa using lt)
        simpa [hx] using a
      step with kd_sc_kind_spec heap x xs[i.val] nodes rep as ⟨r, hr⟩
      cases r with
      | none =>
        simp only [Option.isNone,↓reduceIte,spec_ok]
        refine ⟨by simp,fun all => ?_⟩
        obtain ⟨s,hs⟩ := all i.val (by omega)
        simp [hs] at hr
      | some k =>
        simp only [Option.isNone,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        intro a ha bound
        by_cases b : a < i.val
        · exact prev a b bound
        · have e : a = i.val := by omega
          subst a
          cases eq : scOf xs[i.val] <;> simp [eq] at hr ⊢
    · have top : ¬ i.val < keys.val.length := by simpa [Slice.len_val] using h
      rw [spec_ok]
      exact ⟨fun _ j hj => prev j (by omega) hj,fun _ => rfl⟩
  · simp

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M}

theorem matches_value_spec {part key : Usize} {v : Value} {s : Sc}
    (stored : ValueRep nodes heap part.val v) (wanted : ScalarAt nodes heap key s)
    (live : c.Live 0 prior state) :
    eval.keyed.matches_value c.limbs heap part key state ⦃ r =>
      c.Post 0 prior (fun b => b = true ↔ partMatches v s) r ⦄ := by
  obtain ⟨x,hx,scalar⟩ := wanted
  unfold eval.keyed.matches_value
  by_cases range : ∃ a b, v = .range a b
  · obtain ⟨a,b,rfl⟩ := range
    let pair := Array.to_slice (Array.make 2#usize [key,part])
    have rep : ValuesRep nodes heap pair [x,.range a b] := by
      exact .cons hx (.cons stored .nil)
    obtain ⟨holds,_,call,test⟩ := membership_checked rep
    have result := matches_range scalar test
    obtain ⟨⟨r,t⟩,run,post⟩ := spec_imp_exists (SortHost.comparison live call)
    cases stored with
    | range h =>
    rw [kd_index_cell _ _ h]
    unfold pair at run
    cases r with
    | Err reason =>
      simpa [lift,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,SortHost.Post] using post
    | Ok val =>
      obtain ⟨next,rfl⟩ := post
      rcases val with _ | (_ | _) <;>
        simp [lift,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,SortHost.Post,next,← result]
  · have eq := matches_point (v := v) (by intro a b h; exact range ⟨a,b,h⟩) scalar
    obtain ⟨o,_,call,ord⟩ := s1_op_cmp_checked _ _ _ _ _ _ stored hx
    have same : o = some .Equal ↔ partMatches v s := by
      rw [← eq]
      cases h : opCmp v x <;> rw [h] at ord <;>
        rcases o with _ | (_ | _ | _) <;> simp [KdOptOrd,OrderingRep] at ord ⊢
      all_goals rename_i k; cases k <;> simp_all
    obtain ⟨⟨r,t⟩,run,post⟩ := spec_imp_exists (SortHost.comparison live call)
    cases stored with
    | range => exact (range ⟨_,_,rfl⟩).elim
    | bool h | text h | num h | amt h | list h | inst h | keyed h =>
      rw [kd_index_cell _ _ h]
      cases r with
      | Err reason =>
        simpa [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using post
      | Ok val =>
        obtain ⟨next,rfl⟩ := post
        rcases val with _ | (_ | _ | _) <;>
          simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,SortHost.Post,next,← same]

end Lemma.Proofs
