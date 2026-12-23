module
public import Proofs.Query.StableRowTotal

@[expose] public section
namespace Lemma.Ir.RowFork

open Lemma.Link Lemma.Size Classical

variable {n : Nat} {e : Entry} {π q : Place} {es : List Entry} {o : Outcome}

theorem widening_out (h : TotalLaw (context n) es) :
    ∀ (i : Nat) e, es[i]? = some e → MayOut (wide n) e.place e.outcome := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have mem := placed_slot h.1 (h.2.2 _ (List.mem_of_getElem? he))
    refine .step (.step (h.1.2 i e he) ?_ ?_) ?_
    · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
        simp [eq,Place.IsElement,frame,place,Instance.frame,Frame.positions,Frame.bound]
    · rw [(slot_plain mem).1]
      simp
    · intro r hr v hv
      obtain ⟨j,f,hj,hf,rfl,rfl⟩ := Memo.ofEntries_take hv
      exact ih j hj f hf

theorem fixed_out (mem : q ∈ slots n) (fixed : ¬ MayBePresent (wide n) q)
    (out : MayOut (wide n) q o) :
    o = emptyHead n ∨ o = .val (.list []) ∨ o = .val (.bool true) := by
  obtain ⟨es,h,-⟩ := entry_exists n
  obtain ⟨f,hf,record,rfl⟩ := total_record h mem
  have final : ¬ f.outcome.HasPresent := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
    exact fun present => fixed ⟨_,widening_out h i f hi,present⟩
  have eq := pinned_total (setup n) h hf final _ out
  rw [eq]
  rcases (entry_bounds record).1 with missing | values
  · exfalso
    apply final
    rw [missing]
    simp [absent,Ctx.raise,Outcome.HasPresent,Outcome.sources]
  · exact values

def attempts (n : Nat) (q : Place) : List Outcome :=
  [.val (.bool true),.val (.bool false),.val (.list []),.val (.inst (main n)),
   .val (.inst (representative n)),(context n).raise q.frame .present,
   (context n).raise q.frame .listNotEmpty]

theorem tried (made : MadeP (wide n) (annotations n) (start n) q)
    (h : (wide n).Tries (annotations n) (start n) π q o) : o ∈ attempts n q := by
  rcases h with ⟨hn,⟨v,rfl,out⟩ | ⟨rfl,-⟩⟩ | ⟨_,rfl | ⟨_,b,rfl⟩ | ⟨i,rfl,_,hi⟩⟩
  · rcases fixed_out (made_slot made) hn out with eq | eq | eq <;> cases eq <;> simp [attempts]
  · exact List.mem_cons_of_mem _ (by simp [wide,Ctx.widening,Ctx.wideningCh])
  · simp [attempts,wide,Ctx.widening,Ctx.wideningCh]
  · cases b <;> simp [attempts]
  · rcases made_instance hi with rfl | rfl <;> simp [attempts]

theorem tried_length (h : o ∈ attempts n q) : o.listLen = 0 := by
  simp only [attempts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem trial_length (t : Trial (wide n) (annotations n) (start n) π es)
    (h : Memo.ofEntries es q = some o) : o.listLen = 0 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (mem_of_ofEntries h)
  obtain rfl := Option.some.inj (h.symm.trans (Memo.ofEntries_of_mem t.nodup he))
  exact tried_length (tried (t.made e he) (t.tries e he))

theorem no_first {v : Value} {t : Thunk} {ts : List Thunk}
    (len : (Outcome.val v).listLen = 0) (list : v.asList? = some (t :: ts)) : False := by
  cases v <;> simp [Value.asList?,Outcome.listLen] at list len
  all_goals subst_vars; simp_all

theorem trial_step {rs : List Place} (made : MadeP (wide n) (annotations n) (start n) π)
    (t : Trial (wide n) (annotations n) (start n) π es)
    (h : Step (wide n).ctx (Memo.ofEntries es) π rs o) : rs.length ≤ 2 ∧ o.listLen = 0 := by
  have mem := made_slot made
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases h with
    | givenBound hb => cases hb
    | givenSupplied _ _ _ hr => cases hr
    | givenPresent => exact ⟨by decide,rfl⟩
  · cases h with
    | givenBound hb => cases hb
    | givenSupplied _ _ _ hr => cases hr
    | givenFallback _ _ hm => exact ⟨by simp,trial_length t hm⟩
  · cases h; exact ⟨by decide,rfl⟩
  · cases h with
    | choose hc =>
      cases hc with
      | isTrue _ hb => exact ⟨by simp,trial_length t hb⟩
      | isFalse _ hr =>
        cases hr with
        | default hd => exact ⟨by simp,trial_length t hd⟩
      | other hm => exact ⟨by simp,trial_length t hm⟩
  · cases h with
    | project _ _ _ hm => exact ⟨by simp,trial_length t hm⟩
    | projectNone hm => exact ⟨by simp,trial_length t hm⟩
  · cases h with
    | first hl hv _ =>
      exact (no_first (trial_length t hl) hv).elim
    | firstEmpty => exact ⟨by simp,rfl⟩
    | firstNone hm => exact ⟨by simp,trial_length t hm⟩
  · cases h with
    | «name» _ _ hm => exact ⟨by simp,trial_length t hm⟩
  · cases h with
    | «name» _ _ hm => exact ⟨by simp,trial_length t hm⟩
  · cases h; exact ⟨by decide,rfl⟩

end Lemma.Ir.RowFork
