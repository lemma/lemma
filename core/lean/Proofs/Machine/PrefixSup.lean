module
public import Proofs.Machine.Prefix

/-! Package M (the machine): the reads of a supplied value are a decision tree (the instances at a
path, the paths of an amount, the supplied values). -/

@[expose] public section

namespace Lemma.Ir

theorem InstanceAt.eq_of_agree {c : Ctx} {M1 M2 : Memo} {q : Key} {i1 i2 : Instance}
    {rs1 rs2 : List Place} (h1 : InstanceAt c M1 q i1 rs1) (h2 : InstanceAt c M2 q i2 rs2)
    (hag : ∀ x ∈ rs1, M1 x = M2 x) : i1 = i2 ∧ rs1 = rs2 :=
  InstanceAt.det (Memo.Agree.refl' M2) (h1.congr hag) h2

theorem InstanceAt.div {c : Ctx} {M1 M2 : Memo} {q : Key} {i1 i2 : Instance}
    {rs1 rs2 : List Place} (h1 : InstanceAt c M1 q i1 rs1) (h2 : InstanceAt c M2 q i2 rs2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing i2 rs2 with
  | root hq =>
    cases h2 with
    | root _ => exact ReadsDiv.refl
    | app _ _ _ _ hq' => subst hq; simp at hq'
    | row _ _ _ _ _ _ _ hq' => subst hq; simp at hq'
  | app hi he hm hp hq ih =>
    cases h2 with
    | root hq' => subst hq'; simp at hq
    | app hi' he' hm' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, and_true] at hn
      subst hpp
      cases hn
      refine ReadsDiv.append' (ih hi') (fun _ hag => ?_)
      obtain ⟨a, -⟩ := InstanceAt.eq_of_agree hi hi' hag
      subst a
      rw [he] at he'
      cases he'
      exact ReadsDiv.refl
    | row _ _ _ _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
  | row hi hD hmm hm ht hf hp hq ih =>
    cases h2 with
    | root hq' => subst hq'; simp at hq
    | app _ _ _ _ hq' =>
      have := hq.symm.trans hq'
      have h2 := congrArg List.getLast? this
      simp at h2
    | row hi' hD' hmm' hm' ht' hf' hp' hq' =>
      have e1 := List.append_inj' (hq.symm.trans hq') (by simp)
      obtain ⟨hpp, hn⟩ := e1
      simp only [List.cons.injEq, Segment.position.injEq, and_true, Segment.label.injEq] at hn
      subst hpp
      obtain ⟨hl, hk⟩ := hn
      subst hl
      have hk' : _ = _ := Nat.succ.inj hk
      subst hk'
      refine ReadsDiv.append' (ReadsDiv.append' (ih hi') (fun _ hag => ?_)) (fun heq hag => ?_)
      · obtain ⟨a, -⟩ := InstanceAt.eq_of_agree hi hi' hag
        subst a
        rw [hD] at hD'
        cases hD'
        rw [hmm] at hmm'
        cases hmm'
        exact ReadsDiv.refl
      · have hag1 : ∀ x ∈ _, M1 x = M2 x := fun x hx => hag x (List.mem_append_left _ hx)
        obtain ⟨a, -⟩ := InstanceAt.eq_of_agree hi hi' hag1
        subst a
        rw [hD] at hD'
        cases hD'
        rw [hmm] at hmm'
        cases hmm'
        have hpl := hag _ (List.mem_append_right _ (List.mem_singleton_self _))
        rw [hm, hm'] at hpl
        have hv := Option.some.inj hpl
        cases hv
        rw [ht] at ht'
        cases ht'
        rw [Forces.reads_eq hf hf']
        exact ReadsDiv.refl

theorem PathRead.div {c : Ctx} {M1 M2 : Memo} {q : Key} {o1 o2 : Outcome}
    {rs1 rs2 : List Place} (h1 : PathRead c M1 q o1 rs1) (h2 : PathRead c M2 q o2 rs2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  cases h1 with
  | inst hi hm =>
    cases h2 with
    | inst hi' _ => exact InstanceAt.div hi hi'
    | missing _ _ _ _ _ _ hr hq _ =>
      obtain ⟨n, hn, -⟩ := hm _ _ _ _ hq
      rw [hr] at hn
      cases hn
  | missing hi hmp hD hmm hg hb hr hq hM =>
    cases h2 with
    | inst _ hm' =>
      obtain ⟨n, hn', -⟩ := hm' _ _ _ _ hq
      rw [hr] at hn'
      cases hn'
    | missing hi' hmp' hD' hmm' hg' hb' hr' hq' hM' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := missing_unique hmp hmp' hr hr' (hq.symm.trans hq')
      refine ReadsDiv.append' (InstanceAt.div hi hi') (fun _ hag => ?_)
      obtain ⟨a, -⟩ := InstanceAt.eq_of_agree hi hi' hag
      subst a
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hmm'
      cases hmm'
      exact ReadsDiv.refl

theorem PathsReadW.eq_of_agree {c : Ctx} {M1 M2 : Memo} {w : Outcome} {ks : List Key}
    {os1 os2 : List Outcome} {rs1 rs2 : List Place} (h1 : PathsReadW c M1 w ks os1 rs1)
    (h2 : PathsReadW c M2 w ks os2 rs2) (hag : ∀ x ∈ rs1, M1 x = M2 x) :
    os1 = os2 ∧ rs1 = rs2 :=
  PathsReadW.det (Memo.Agree.refl' M2) (h1.congr hag) h2

theorem PathsReadW.div {c : Ctx} {M1 M2 : Memo} {w : Outcome} {ks : List Key}
    {os1 os2 : List Outcome} {rs1 rs2 : List Place} (h1 : PathsReadW c M1 w ks os1 rs1)
    (h2 : PathsReadW c M2 w ks os2 rs2) : ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing os2 rs2 with
  | nil => cases h2; exact ReadsDiv.refl
  | read hok h1 _ ih =>
    cases h2 with
    | read _ h1' hr' => exact ReadsDiv.append (PathRead.div h1 h1') (fun _ => ih hr')
    | wrong hw _ => exact (hw hok).elim
  | wrong hw _ ih =>
    cases h2 with
    | read hok _ _ => exact (hw hok).elim
    | wrong _ hr' => exact ih hr'

mutual

theorem ReadsSup.div {c : Ctx} {M1 M2 : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs1 rs2 : List Place} {o1 o2 : Outcome}
    (h1 : ReadsSup c M1 Φ i l Tm T rv rs1 o1) (h2 : ReadsSup c M2 Φ i l Tm T rv rs2 o2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  cases h1 with
  | wrong hn =>
    cases h2 with
    | wrong _ => exact ReadsDiv.refl
    | bool => exact (hn Shape.boolean).elim
    | num hf => exact (hn (Shape.number hf)).elim
    | text hs => exact (hn hs).elim
    | amount hs => exact (hn hs).elim
    | ratio hs => exact (hn hs).elim
    | range hs => exact (hn hs).elim
    | list hs => exact (hn hs).elim
    | rowsInst hS => subst hS; exact (hn Shape.rowsInst).elim
    | rowsRow => exact (hn Shape.rowsRow).elim
  | bool =>
    cases h2 with
    | wrong hn => exact (hn Shape.boolean).elim
    | bool => exact ReadsDiv.refl
  | num hf =>
    cases h2 with
    | wrong hn => exact (hn (Shape.number hf)).elim
    | num _ => exact ReadsDiv.refl
  | text hs =>
    cases h2 with
    | wrong hn => exact (hn hs).elim
    | text _ => exact ReadsDiv.refl
  | amount hs hj hg ho =>
    cases h2 with
    | wrong hn => exact (hn hs).elim
    | amount _ hj' hg' ho' =>
      refine ReadsDiv.append' (PathsReadW.div hj hj') (fun _ hag => ?_)
      obtain ⟨a, -⟩ := PathsReadW.eq_of_agree hj hj' hag
      subst a
      exact ReadsDiv.refl
  | ratio hs ho =>
    cases h2 with
    | wrong hn => exact (hn hs).elim
    | ratio _ ho' => exact ReadsDiv.refl
  | range hs ha hb ho =>
    cases h2 with
    | wrong hn => exact (hn hs).elim
    | range _ ha' hb' ho' =>
      exact ReadsDiv.append (ReadsSup.div ha ha') (fun _ => ReadsSup.div hb hb')
  | list hs hi ho =>
    cases h2 with
    | wrong hn => exact (hn hs).elim
    | list _ hi' ho' => exact ReadsItems.div hi hi'
  | rowsInst hS =>
    cases h2 with
    | wrong hn => subst hS; exact (hn Shape.rowsInst).elim
    | rowsInst hS' => exact ReadsDiv.refl
  | rowsRow =>
    cases h2 with
    | wrong hn => exact (hn Shape.rowsRow).elim
    | rowsRow => exact ReadsDiv.refl

theorem ReadsItems.div {c : Ctx} {M1 M2 : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs1 rs2 : List Place} {os1 os2 : List Outcome}
    (h1 : ReadsItems c M1 Φ i l Tm e xs rs1 os1) (h2 : ReadsItems c M2 Φ i l Tm e xs rs2 os2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  cases h1 with
  | nil => cases h2 with | nil => exact ReadsDiv.refl
  | cons hx hr =>
    cases h2 with
    | cons hx' hr' => exact ReadsDiv.append (ReadsSup.div hx hx') (fun _ => ReadsItems.div hr hr')

end

end Lemma.Ir
