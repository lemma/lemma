module
public import Proofs.Query.FieldRuns
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {ctx : context.Ctx} {h : heap.Heap} {sel : Selection} {seeds : Slice Bool}
    {frame : cells.FrameBuffer M} {outer : plan.premises.TableBuffer M (alloc.vec.Vec Usize)}
    {word : plan.premises.TableBuffer M Usize} {bits : plan.premises.TableBuffer M Bool}
    {idx : table.IndexBuffer M} {keep : Nat × Bool → Prop} {limit : Nat}

def FieldWrites (idx : table.IndexBuffer M) (m : Machine)
    (live : M → List Event → Prop) (limit : Nat) :=
  ∀ t u key value added state prior, t.entries.val.length < limit →
    table.KeyTable.insert t key value = ok (added,u) → live state prior → Passed m prior →
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (idx.remember state t key value = ok (.Ok added,next,u) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      (idx.remember state t key value = ok (.Err .Refused,next,t) ∧
        GrowthStop m (prior ++ writes) .Refused)

theorem field_runs (space : limit ≤ Usize.max) (index : FieldWrites idx m live limit)
    (calls : ∀ (label : Usize × Bool) state prior, live state prior → Passed m prior →
      retain_label frame outer word bits idx.plantypingSlotSelfUsizeInst ctx h sel seeds label state
        ⦃ r => Verdict m live prior h (keep (label.1.val,label.2)) r ⦄) :
    FieldRuns frame outer word bits idx m live ctx h sel seeds keep limit := by
  intro g t n state prior few cache active paid
  obtain ⟨hit,get,read⟩ := cache.lookup g
  have root : (if g.instance = 0#usize then ok 1#usize else ok 0#usize) =
      ok (fieldBit (fieldOf g).2) := by
    simp only [fieldBit,fieldOf,decide_eq_true_eq]; split <;> split <;> first | rfl | scalar_tac
  have bit : decide (g.instance = 0#usize) = (fieldOf g).2 := by simp [fieldOf]; scalar_tac
  unfold fieldKey at get
  simp only [decide_label,root,bind_ok,get,bit]
  cases hit with
  | some v =>
    rw [spec_ok]
    refine ⟨rfl,[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨active,paid,⟨cache.valid,cache.size.trans (Nat.le_succ n),cache.read⟩,_,rfl,read v rfl⟩
  | none =>
    obtain ⟨⟨r,h1,s⟩,call,eq,writes,fit,result⟩ := spec_imp_exists
      (calls (g.label,(fieldOf g).2) state prior active paid)
    dsimp only at eq result
    subst h1
    simp only [call,uncurry,bind_ok]
    rcases result with ⟨alive,pass,b,rfl,answer⟩ | ⟨rfl,stop⟩
    case inr =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_ok,spec_ok]
      exact ⟨rfl,_,fit,.inr ⟨rfl,stop⟩⟩
    obtain ⟨added,u,ins,new⟩ := cache.store (g := g) (few.trans_le space) answer
    obtain ⟨more,room,next,done⟩ := index _ _ _ _ _ _ _ (cache.size.trans_lt few) ins alive pass
    unfold fieldKey at done
    rcases done with ⟨step,now,passed⟩ | ⟨step,stop⟩
    · cases b <;> simp only [fieldBit, Bool.false_eq_true,↓reduceIte] at step <;>
        simp only [fieldBit,Bool.false_eq_true,↓reduceIte,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,step,uncurry,spec_ok] <;>
        exact ⟨rfl,_,fit.append room,.inl ⟨by rwa [← List.append_assoc],
          by rwa [← List.append_assoc],new,_,rfl,answer⟩⟩
    · cases b <;> simp only [fieldBit, Bool.false_eq_true,↓reduceIte] at step <;>
        simp [fieldBit,Bool.false_eq_true,↓reduceIte,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,step,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok] <;>
        exact ⟨rfl,_,fit.append room,.inr ⟨rfl,by rwa [← List.append_assoc]⟩⟩

end Lemma.Ir.Execution.Conditions
