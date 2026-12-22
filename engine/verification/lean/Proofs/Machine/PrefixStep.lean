module
public import Proofs.Machine.PrefixSup

/-! The rule of a place is a decision tree on the outcomes of the places
it reads (`Step.div`), so a place that the rule needs is read by every rule from a memo with the
outcomes read before. -/

@[expose] public section

namespace Lemma.Ir

namespace ReadsDiv

variable {M1 M2 : Memo}

/-- A list is read, and what is read after depends on its elements. -/
theorem listHead {x : Place} {v1 v2 : Value} {ts1 ts2 : List Thunk} {a : List Thunk → List Place}
    (hl : M1 x = some (.val v1)) (hl' : M2 x = some (.val v2)) (hv : v1.asList? = some ts1)
    (hv' : v2.asList? = some ts2) (h : ts1 = ts2 → ReadsDiv M1 M2 (a ts1) (a ts2)) :
    ReadsDiv M1 M2 (x :: a ts1) (x :: a ts2) :=
  ReadsDiv.read hl hl' (fun he => by
    cases he
    rw [hv] at hv'
    cases hv'
    exact h rfl)

end ReadsDiv

/-- The rule is a decision tree on the outcomes of the places it reads: two rules of one place from
two memos read the same places, or have a common prefix of reads on which the memos differ. -/
theorem Step.div {c : Ctx} {M1 M2 : Memo} {π : Place} {rs1 rs2 : List Place} {o1 o2 : Outcome}
    (h1 : Step c M1 π rs1 o1) (h2 : Step c M2 π rs2 o2) : ReadsDiv M1 M2 rs1 rs2 := by
  cases h1 with
  | boolean => cases h2; exact ReadsDiv.refl
  | number => cases h2; exact ReadsDiv.refl
  | text => cases h2; exact ReadsDiv.refl
  | self => cases h2; exact ReadsDiv.refl
  | apply => cases h2; exact ReadsDiv.refl
  | list => cases h2; exact ReadsDiv.refl
  | givenPresent hb hr =>
    cases h2 with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent _ _ => exact ReadsDiv.refl
  | violate hg ho =>
    cases h2 with
    | violate hg' ho' => exact ReadsDiv.refl
  | name hD hm hh =>
    cases h2 with
    | name hD' hm' hh' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact ReadsDiv.refl
  | binder ht hf =>
    cases h2 with
    | binder ht' hf' =>
      rw [ht] at ht'
      cases ht'
      rw [Forces.reads_eq hf hf']
      exact ReadsDiv.refl
  | project he hD hm hh =>
    cases h2 with
    | project he' hD' hm' hh' =>
      refine ReadsDiv.read he he' (fun e => ?_)
      cases e
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact ReadsDiv.refl
    | projectNone he' hn => exact ReadsDiv.read he he' (fun e => (hn _ e.symm).elim)
  | projectNone he hn =>
    cases h2 with
    | project he' _ _ _ => exact ReadsDiv.read he he' (fun e => (hn _ e).elim)
    | projectNone he' hn' => exact ReadsDiv.refl
  | givenBound hb hf =>
    cases h2 with
    | givenBound hb' hf' =>
      rw [hb] at hb'
      cases hb'
      rw [Forces.reads_eq hf hf']
      exact ReadsDiv.refl
    | givenSupplied hb' _ _ _ _ => rw [hb] at hb'; cases hb'
    | givenFallback hb' _ _ => rw [hb] at hb'; cases hb'
    | givenPresent hb' _ => rw [hb] at hb'; cases hb'
  | givenSupplied hb hD hm hr hs =>
    cases h2 with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' hs' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rw [hr] at hr'
      cases hr'
      exact ReadsSup.div hs hs'
    | givenFallback hb' hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent hb' hr' => rw [hr] at hr'; cases hr'
  | givenFallback hb hr hh =>
    cases h2 with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied hb' hD' hm' hr' _ => rw [hr] at hr'; cases hr'
    | givenFallback hb' hr' hh' => exact ReadsDiv.refl
  | unit hg hs ho =>
    cases h2 with
    | unit hg' hs' ho' =>
      refine ReadsDiv.of_prefix (fun hag => ?_)
      have hos := Gets.det (Memo.Agree.refl' M2) (hg.congr hag) hg'
      subst hos
      rfl
  | sizeOf hΦ hD he hh ho =>
    cases h2 with
    | sizeOf hΦ' hD' he' hh' ho' =>
      rw [hD] at hD'
      cases hD'
      rw [he] at he'
      cases he'
      exact ReadsDiv.refl
  | prim hg ho => cases h2; exact ReadsDiv.refl
  | range hg ho => cases h2; exact ReadsDiv.refl
  | isVeto => cases h2; exact ReadsDiv.refl
  | lower hg ho => cases h2; exact ReadsDiv.refl
  | upper hg ho => cases h2; exact ReadsDiv.refl
  | member hg ho => cases h2; exact ReadsDiv.refl
  | and hg ho =>
    cases h2 with
    | and hg' ho' => exact GetJunction.div hg hg'
  | or hg ho =>
    cases h2 with
    | or hg' ho' => exact GetJunction.div hg hg'
  | choose hc =>
    cases h2 with
    | choose hc' => exact Chooses.div hc hc'
  | append hg ho => cases h2; exact ReadsDiv.refl
  | map hl hv =>
    cases h2 with
    | map hl' hv' => exact ReadsDiv.refl
    | mapNone hl' hn => exact ReadsDiv.refl
  | mapNone hl hn =>
    cases h2 with
    | map hl' hv' => exact ReadsDiv.refl
    | mapNone hl' hn' => exact ReadsDiv.refl
  | filter hl hv hg ho =>
    cases h2 with
    | filter hl' hv' hg' ho' => exact ReadsDiv.listHead hl hl' hv hv' (fun e => by subst e; exact ReadsDiv.refl)
    | filterNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | filterNone hl hn =>
    cases h2 with
    | filter hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | filterNone hl' hn' => exact ReadsDiv.refl
  | sort hl hv hg ho =>
    cases h2 with
    | sort hl' hv' hg' ho' => exact ReadsDiv.listHead hl hl' hv hv' (fun e => by subst e; exact ReadsDiv.refl)
    | sortNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | sortNone hl hn =>
    cases h2 with
    | sort hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | sortNone hl' hn' => exact ReadsDiv.refl
  | find hl hv hf =>
    cases h2 with
    | find hl' hv' hf' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      exact Finds.div hf hf'
    | findNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | findNone hl hn =>
    cases h2 with
    | find hl' hv' _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | findNone hl' hn' => exact ReadsDiv.refl
  | any hl hv hg ho =>
    cases h2 with
    | any hl' hv' hg' ho' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      exact GetJunction.div hg hg'
    | anyNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | anyNone hl hn =>
    cases h2 with
    | any hl' hv' _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | anyNone hl' hn' => exact ReadsDiv.refl
  | all hl hv hg ho =>
    cases h2 with
    | all hl' hv' hg' ho' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      exact GetJunction.div hg hg'
    | allNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | allNone hl hn =>
    cases h2 with
    | all hl' hv' _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | allNone hl' hn' => exact ReadsDiv.refl
  | sum hl hv hg ho =>
    cases h2 with
    | sum hl' hv' hg' ho' => exact ReadsDiv.listHead hl hl' hv hv' (fun e => by subst e; exact ReadsDiv.refl)
    | sumNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | sumNone hl hn =>
    cases h2 with
    | sum hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | sumNone hl' hn' => exact ReadsDiv.refl
  | product hl hv hg ho =>
    cases h2 with
    | product hl' hv' hg' ho' => exact ReadsDiv.listHead hl hl' hv hv' (fun e => by subst e; exact ReadsDiv.refl)
    | productNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | productNone hl hn =>
    cases h2 with
    | product hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | productNone hl' hn' => exact ReadsDiv.refl
  | top hg ho => cases h2; exact ReadsDiv.refl
  | first hl hv hf =>
    cases h2 with
    | first hl' hv' hf' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      rw [Forces.reads_eq hf hf']
      exact ReadsDiv.refl
    | firstEmpty hl' hv' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
    | firstNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | firstEmpty hl hv =>
    cases h2 with
    | first hl' hv' _ =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
    | firstEmpty hl' hv' => exact ReadsDiv.refl
    | firstNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | firstNone hl hn =>
    cases h2 with
    | first hl' hv' _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | firstEmpty hl' hv' => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | firstNone hl' hn' => exact ReadsDiv.refl
  | last hl hv ht hf =>
    cases h2 with
    | last hl' hv' ht' hf' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      rw [ht] at ht'
      cases ht'
      rw [Forces.reads_eq hf hf']
      exact ReadsDiv.refl
    | lastEmpty hl' hv' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      simp at ht
    | lastNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | lastEmpty hl hv =>
    cases h2 with
    | last hl' hv' ht' _ =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      simp at ht'
    | lastEmpty hl' hv' => exact ReadsDiv.refl
    | lastNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | lastNone hl hn =>
    cases h2 with
    | last hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | lastEmpty hl' hv' => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | lastNone hl' hn' => exact ReadsDiv.refl
  | unique hl hv hk ho =>
    cases h2 with
    | unique hl' hv' hk' ho' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      exact Keys.div hk hk'
    | uniqueNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | uniqueNone hl hn =>
    cases h2 with
    | unique hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | uniqueNone hl' hn' => exact ReadsDiv.refl
  | index hl hv hk ho =>
    cases h2 with
    | index hl' hv' hk' ho' =>
      refine ReadsDiv.read hl hl' (fun e => ?_)
      cases e
      rw [hv] at hv'
      cases hv'
      exact Keys.div hk hk'
    | indexNone hl' hn => exact ReadsDiv.read hl hl' (fun e => (hn _ e.symm).elim)
  | indexNone hl hn =>
    cases h2 with
    | index hl' hv' _ _ => exact ReadsDiv.read hl hl' (fun e => (hn _ e).elim)
    | indexNone hl' hn' => exact ReadsDiv.refl
  | lookup hg ho => cases h2; exact ReadsDiv.refl

/-- If a rule from `M1` reads `q` after `pre`, and `M2` has what `M1` has on `pre`, then every rule
from `M2` of the place reads `q`. -/
theorem Step.read_forced {c : Ctx} {M1 M2 : Memo} {π q : Place} {pre post rs2 : List Place}
    {o1 o2 : Outcome} (h1 : Step c M1 π (pre ++ q :: post) o1) (h2 : Step c M2 π rs2 o2)
    (hag : ∀ r ∈ pre, M1 r = M2 r) : q ∈ rs2 := by
  rcases Step.div h1 h2 with h | ⟨w, a, b, ha, hb, x, hx, hne⟩
  · rw [← h]; simp
  · rw [hb]
    rcases List.append_eq_append_iff.mp ha with ⟨a', hw, hq⟩ | ⟨c', hpre, _⟩
    · cases a' with
      | nil =>
        simp only [List.append_nil] at hw
        subst hw
        exact absurd (hag x hx) hne
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at hq
        have : q ∈ w := by
          rw [hw, ← hq.1]
          simp
        exact List.mem_append_left _ this
    · exact absurd (hag x (by rw [hpre]; exact List.mem_append_left _ hx)) hne

end Lemma.Ir
