module
public import Proofs.RankInvSpec

/-! Every place that the rule of a place reads has an outcome in the memo (`CORE.md` 7.1): the
reads of a `Step` are all places of `M`. So in a memo of framed and ranked places, every place a
rule reads is framed and ranked. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Every place of the list has an outcome in the memo. -/
def InMemo (M : Memo) (rs : List Place) : Prop := ∀ r ∈ rs, ∃ o, M r = some o

theorem InMemo.nil {M : Memo} : InMemo M [] := fun r hr => by simp at hr

theorem InMemo.single {M : Memo} {r : Place} {o : Outcome} (h : M r = some o) : InMemo M [r] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨o, h⟩

theorem InMemo.append {M : Memo} {a b : List Place} (ha : InMemo M a) (hb : InMemo M b) :
    InMemo M (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem InMemo.cons {M : Memo} {r : Place} {o : Outcome} {b : List Place} (h : M r = some o)
    (hb : InMemo M b) : InMemo M (r :: b) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨o, h⟩
  · exact hb x hx

theorem forces_inMemo {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : InMemo M rs := by
  cases h with
  | ready => exact InMemo.nil
  | pending h => exact InMemo.single h

theorem gets_inMemo {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    InMemo M ps := by
  induction h with
  | nil => exact InMemo.nil
  | cons h _ ih => exact InMemo.cons h ih

theorem getJunction_inMemo {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : InMemo M rs := by
  induction h with
  | nil => exact InMemo.nil
  | hit h _ => exact InMemo.single h
  | next h _ _ ih => exact InMemo.cons h ih

theorem chooses_inMemo {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) : InMemo M rs := by
  induction h with
  | default h => exact InMemo.single h
  | isTrue hc hb => exact InMemo.cons hc (InMemo.single hb)
  | isFalse hc _ ih => exact InMemo.cons hc ih
  | other hc _ => exact InMemo.single hc

theorem finds_inMemo {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    InMemo M rs := by
  induction h with
  | nil => exact InMemo.nil
  | isTrue hc h => exact InMemo.cons hc (forces_inMemo h)
  | isFalse hc _ ih => exact InMemo.cons hc ih
  | other hc _ => exact InMemo.single hc

theorem keys_inMemo {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) : InMemo M rs := by
  induction h with
  | nil => exact InMemo.nil
  | cons hf _ hk _ ih =>
    exact ((forces_inMemo hf).append (gets_inMemo hk)).append ih
  | none hf _ _ ih => exact (forces_inMemo hf).append ih

theorem instanceAt_inMemo {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : InMemo M rs := by
  induction h with
  | root => exact InMemo.nil
  | app _ _ hm _ _ ih => exact ih.append (InMemo.single hm)
  | row _ _ _ hm _ hf _ _ ih =>
    exact (ih.append (InMemo.single hm)).append (forces_inMemo hf)

theorem pathRead_inMemo {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : InMemo M rs := by
  cases h with
  | inst hi _ => exact instanceAt_inMemo hi
  | missing hi _ _ _ _ _ _ _ hM => exact (instanceAt_inMemo hi).append (InMemo.single hM)

theorem pathsReadW_inMemo {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) : InMemo M rs := by
  induction h with
  | nil => exact InMemo.nil
  | read _ hp _ ih => exact (pathRead_inMemo hp).append ih
  | wrong _ _ ih => exact ih

theorem sizePlaces_inMemo {M : Memo} {names : List (Nat × Nat)} {os osS : List Outcome}
    (h : Gets M (sizePlaces names os) osS) : InMemo M (sizePlaces names os) := gets_inMemo h

mutual

theorem readsSup_inMemo {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    InMemo M rs := by
  cases h with
  | wrong _ => exact InMemo.nil
  | bool => exact InMemo.nil
  | num _ => exact InMemo.nil
  | text _ => exact InMemo.nil
  | amount _ hj hg _ => exact (pathsReadW_inMemo hj).append (gets_inMemo hg)
  | ratio _ _ => exact InMemo.nil
  | range _ ha hb _ => exact (readsSup_inMemo ha).append (readsSup_inMemo hb)
  | list _ hr _ => exact readsItems_inMemo hr
  | rowsInst _ => exact InMemo.nil
  | rowsRow => exact InMemo.nil

theorem readsItems_inMemo {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : InMemo M rs := by
  cases h with
  | nil => exact InMemo.nil
  | cons hx hr => exact (readsSup_inMemo hx).append (readsItems_inMemo hr)

end

/-- Every place that the rule of a place reads has an outcome in the memo. -/
theorem step_inMemo {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) : InMemo M rs := by
  cases h with
  | boolean => exact InMemo.nil
  | number => exact InMemo.nil
  | text => exact InMemo.nil
  | self => exact InMemo.nil
  | name _ _ h => exact InMemo.single h
  | binder _ h => exact forces_inMemo h
  | project he _ _ h => exact InMemo.cons he (InMemo.single h)
  | projectNone he _ => exact InMemo.single he
  | apply => exact InMemo.nil
  | givenBound _ h => exact forces_inMemo h
  | givenSupplied _ _ _ _ h => exact readsSup_inMemo h
  | givenFallback _ _ h => exact InMemo.single h
  | givenPresent _ _ => exact InMemo.nil
  | unit h hs _ =>
    exact (gets_inMemo h).append (gets_inMemo hs)
  | sizeOf _ _ _ h _ => exact InMemo.single h
  | prim h _ => exact gets_inMemo h
  | range h _ => exact gets_inMemo h
  | lower h _ => exact gets_inMemo h
  | upper h _ => exact gets_inMemo h
  | member h _ => exact gets_inMemo h
  | and h _ => exact getJunction_inMemo h
  | or h _ => exact getJunction_inMemo h
  | choose h => exact chooses_inMemo h
  | violate h _ => exact gets_inMemo h
  | list => exact InMemo.nil
  | append h _ => exact gets_inMemo h
  | map hl _ => exact InMemo.single hl
  | mapNone hl _ => exact InMemo.single hl
  | filter hl _ h _ => exact InMemo.cons hl (gets_inMemo h)
  | filterNone hl _ => exact InMemo.single hl
  | sort hl _ h _ => exact InMemo.cons hl (gets_inMemo h)
  | sortNone hl _ => exact InMemo.single hl
  | find hl _ h => exact InMemo.cons hl (finds_inMemo h)
  | findNone hl _ => exact InMemo.single hl
  | any hl _ h _ => exact InMemo.cons hl (getJunction_inMemo h)
  | anyNone hl _ => exact InMemo.single hl
  | all hl _ h _ => exact InMemo.cons hl (getJunction_inMemo h)
  | allNone hl _ => exact InMemo.single hl
  | sum hl _ h _ => exact InMemo.cons hl (gets_inMemo h)
  | sumNone hl _ => exact InMemo.single hl
  | product hl _ h _ => exact InMemo.cons hl (gets_inMemo h)
  | productNone hl _ => exact InMemo.single hl
  | top h _ => exact gets_inMemo h
  | first hl _ h => exact InMemo.cons hl (forces_inMemo h)
  | firstEmpty hl _ => exact InMemo.single hl
  | firstNone hl _ => exact InMemo.single hl
  | last hl _ _ h => exact InMemo.cons hl (forces_inMemo h)
  | lastEmpty hl _ => exact InMemo.single hl
  | lastNone hl _ => exact InMemo.single hl
  | unique hl _ h _ => exact InMemo.cons hl (keys_inMemo h)
  | uniqueNone hl _ => exact InMemo.single hl
  | index hl _ h _ => exact InMemo.cons hl (keys_inMemo h)
  | indexNone hl _ => exact InMemo.single hl
  | lookup h _ => exact gets_inMemo h

/-- A place that the rule of a place reads is framed and ranked, in a memo of such places. -/
theorem step_reads_framedR {c : Ctx} {A : Annotations} {M : Memo} (hM : MemoR c A M) {π : Place}
    {rs : List Place} {o : Outcome} (h : Step c M π rs o) : ∀ r ∈ rs, FramedR c A r := by
  intro r hr
  obtain ⟨o', ho⟩ := step_inMemo h r hr
  exact (hM r o' ho).1

end Lemma.Ir
