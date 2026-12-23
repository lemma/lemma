module
public import Proofs.RecursiveRowAdmission
public import Proofs.Cover.Step5

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {es : List Entry} {Mi : Memo}

/-- What the rule of a covered place reads is covered, and so is its outcome. -/
theorem step_cv (E : Env c A es Mi)
    (hG : ∀ π o, Mi π = some o → CV c A es π → OCE c A es o)
    {π : Place} {rs : List Place} {o : Outcome} (h : Step c Mi π rs o) (hπ : CV c A es π)
    (he : ∃ e ∈ es, e.place = π) :
    (∀ r ∈ rs, CV c A es r) ∧ OCE c A es o := by
  cases h with
  | boolean => exact ⟨by simp, VC.bool _⟩
  | number => exact ⟨by simp, VC.num _⟩
  | text => exact ⟨by simp, VC.text _⟩
  | self => exact ⟨by simp, VC.inst hπ.2.1⟩
  | @name Φ l D m o hD hm h =>
    have hr := cv_member E hπ.2.1 hD hm h
    exact ⟨by simpa using hr, hG _ _ h hr⟩
  | @binder Φ k t rs o ht h =>
    refine forces_cv hG ?_ h
    obtain ⟨b, hb, hbt⟩ := List.mem_map.mp (List.mem_of_getElem? ht)
    rw [← hbt]
    exact hπ.2.2 b hb
  | @project Φ e l ds ty j D m o he' hD hm h =>
    have h1 : CV c A es ⟨Φ, e⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    have hj := IC.of_oc (hG _ _ he' h1)
    have h2 := cv_member E hj hD hm h
    refine ⟨fun r hr => ?_, hG _ _ h h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  | @projectNone Φ e l ds ty o he' hn =>
    have h1 : CV c A es ⟨Φ, e⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using h1, hG _ _ he' h1⟩
  | @apply Φ f n args =>
    refine ⟨by simp, VC.inst (IC.mk ?_ ?_)⟩
    · obtain ⟨e', he', hp⟩ := he
      exact Made.apply he' hp
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      exact TC.of_cv (cv_part E hπ (by rfl) (by simp [Expr.parts]; exact ⟨a0.1, ha0⟩))
  | @givenBound Φ l fb t rt o hb h =>
    obtain ⟨a, ha, rfl⟩ := argument_mem hb
    exact forces_cv hG (hπ.2.1.arg a ha) h
  | @givenSupplied Φ l fb D m rv rr o hb hD hm hr h =>
    refine readsSup_cv E hG h ?_
    intro dd n j hj hty hrv
    subst hrv
    obtain ⟨e', he', hp⟩ := he
    refine IC.mk (Made.row hπ.2.1.made he' hp hb hD hm hty hr hj) ?_
    intro a ha
    obtain ⟨G,y,n,hd,hy,eq⟩ := RecursiveRows.captured_origin ha
    rw [eq]
    have owner : Φ.instance ∈ answerInstances es Φ.instance.definition :=
      mem_answerInstances.mpr ⟨rfl,e',he',by rw [hp]⟩
    exact TC.pending (Or.inl (rootPlaces_member owner hd hy)) hπ.2.1
      (by simp [Instance.frame, Frame.bound])
  | @givenFallback Φ l e o hb hr h =>
    have h1 : CV c A es ⟨Φ, e⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using h1, hG _ _ h h1⟩
  | givenPresent hb hr => exact ⟨by simp, OC.raise _ _ _⟩
  | @unit Φ fs os osS o h hs ho =>
    have hps : ∀ p ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)), CV c A es p := by
      intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      exact cv_part E hπ (by rfl) (by simp [Expr.parts]; exact ⟨f.2.1, f.2.2.1, f.2.2.2, by simpa using hf⟩)
    have hos := gets_cv hG h hps
    obtain ⟨s1, s2⟩ := sizePlaces_cv E hG hos hs
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hps r hr
      · exact s1 r hr
    · refine strict_oc (fun x hx => ?_) ho (fun vs _ o' ho' => unitOut_oc ho')
      rcases List.mem_append.mp hx with hx | hx
      · exact hos x hx
      · exact s2 x hx
  | @sizeOf Φ m u D e oe o hΦ hD hsz h ho =>
    have hcov := rootPlaces_size (P := c.prog) (A := A) (M := Memo.ofEntries es)
      (I := answerInstances es) (E.inst h) hD hsz
    rw [← hΦ] at hcov
    have hr : CV c A es ⟨Φ, e⟩ := ⟨Or.inl hcov, hπ.2⟩
    exact ⟨by simpa using hr, sizeOut_oc ho⟩
  | @prim Φ op es' os o h ho =>
    have hps := cv_places (Φ := Φ) (xs := es') (fun x hx =>
      cv_part E hπ (by rfl) (by simpa [Expr.parts] using hx))
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs _ o' ho' => primOut_oc ho')⟩
  | @range Φ lo hi os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, lo⟩ : Place), ⟨Φ, hi⟩], CV c A es p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => rangeOut_oc hv ho')⟩
  | @isVeto Φ e o read =>
    have child : CV c A es ⟨Φ, e⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    refine ⟨by simpa using child, ?_⟩
    unfold Outcome.inspectVeto
    split
    · exact VC.bool _
    · exact hG _ _ read child
  | @lower Φ e' os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, e'⟩ : Place)], CV c A es p := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => endOut_oc hv ho')⟩
  | @upper Φ e' os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, e'⟩ : Place)], CV c A es p := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => endOut_oc hv ho')⟩
  | @member Φ x r os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, x⟩ : Place), ⟨Φ, r⟩], CV c A es p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => memberOut_oc ho')⟩
  | @and Φ es' rs os o h ho =>
    have hps := cv_places (Φ := Φ) (xs := es') (fun x hx =>
      cv_part E hπ (by rfl) (by simpa [Expr.parts] using hx))
    exact ⟨(junction_cv hG h hps).1, junction_oc ho⟩
  | @or Φ es' rs os o h ho =>
    have hps := cv_places (Φ := Φ) (xs := es') (fun x hx =>
      cv_part E hπ (by rfl) (by simpa [Expr.parts] using hx))
    exact ⟨(junction_cv hG h hps).1, junction_oc ho⟩
  | @choose Φ d bs ty rs o h =>
    refine chooses_cv hG h (cv_part E hπ (by rfl) (by simp [Expr.parts])) ?_
    intro b hb
    rw [List.mem_reverse] at hb
    constructor
    · exact cv_part E hπ (by rfl) (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb, Or.inl rfl⟩)
    · exact cv_part E hπ (by rfl) (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb, Or.inr rfl⟩)
  | @violate Φ g es' ty os o h ho =>
    have hps := cv_places (Φ := Φ) (xs := es') (fun x hx =>
      cv_part E hπ (by rfl) (by simpa [Expr.parts] using hx))
    refine ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs _ o' ho' => ?_)⟩
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact OC.raise _ _ _
  | @list Φ es' ty =>
    refine ⟨by simp, VC.list fun t ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact TC.of_cv (cv_part E hπ (by rfl) (by simpa [Expr.parts] using hx))
  | @append Φ a b os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, a⟩ : Place), ⟨Φ, b⟩], CV c A es p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => appendOut_oc hv ho')⟩
  | @map Φ l body ts v hl hv =>
    have hop := cv_operand E hπ (e := .map l body) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (by rfl) hl hv hlv
    refine ⟨by simpa using hop, VC.list fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp ht
    exact TC.of_cv (hpos j ts[j] (List.getElem?_eq_getElem hj))
  | @mapNone Φ l body o hl hn =>
    have hop := cv_operand E hπ (e := .map l body) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @filter Φ l cond ts os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .filter l cond) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .filter l cond) (by rfl) hl hv hlv
    have hps := elementPlaces_cv hpos
    refine ⟨fun r hr => ?_, strict_oc (gets_cv hG h hps) ho (fun vs _ o' ho' => ?_)⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hop
      · exact hps r hr
    · simp only [Option.some.injEq] at ho'
      subst ho'
      exact VC.list fun t ht => hts t (Lemma.Ir.ListKeysProof.keep_sub t ht)
  | @filterNone Φ l cond o hl hn =>
    have hop := cv_operand E hπ (e := .filter l cond) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @sort Φ l key dir ts os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .sort l key dir) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .sort l key dir) (by rfl) hl hv hlv
    have hps := elementPlaces_cv hpos
    refine ⟨fun r hr => ?_, strict_oc (gets_cv hG h hps) ho (fun vs _ o' ho' => ?_)⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hop
      · exact hps r hr
    · simp only [Option.some.injEq] at ho'
      subst ho'
      exact VC.list fun t ht => hts t (sortThunks_sub t ht)
  | @sortNone Φ l key dir o hl hn =>
    have hop := cv_operand E hπ (e := .sort l key dir) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @find Φ l cond ts rs o v hl hv h =>
    have hop := cv_operand E hπ (e := .find l cond) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .find l cond) (by rfl) hl hv hlv
    obtain ⟨f1, f2⟩ := finds_cv hG h hts (fun i t ht => by
      have := hpos i t ht
      rwa [Nat.add_comm])
    refine ⟨fun r hr => ?_, f2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact f1 r hr
  | @findNone Φ l cond o hl hn =>
    have hop := cv_operand E hπ (e := .find l cond) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @any Φ l cond ts rs os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .any l cond) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .any l cond) (by rfl) hl hv hlv
    obtain ⟨j1, j2⟩ := junction_cv hG h (elementPlaces_cv hpos)
    refine ⟨fun r hr => ?_, junction_oc ho⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact j1 r hr
  | @anyNone Φ l cond o hl hn =>
    have hop := cv_operand E hπ (e := .any l cond) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @all Φ l cond ts rs os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .all l cond) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .all l cond) (by rfl) hl hv hlv
    obtain ⟨j1, j2⟩ := junction_cv hG h (elementPlaces_cv hpos)
    refine ⟨fun r hr => ?_, junction_oc ho⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact j1 r hr
  | @allNone Φ l cond o hl hn =>
    have hop := cv_operand E hπ (e := .all l cond) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @sum Φ l body ty ts os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .sum l body ty) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .sum l body ty) (by rfl) hl hv hlv
    have hps := elementPlaces_cv hpos
    refine ⟨fun r hr => ?_, strict_oc (gets_cv hG h hps) ho (fun vs hv' o' ho' => sumOut_oc hv' ho')⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact hps r hr
  | @sumNone Φ l body ty o hl hn =>
    have hop := cv_operand E hπ (e := .sum l body ty) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @product Φ l body ts os o v hl hv h ho =>
    have hop := cv_operand E hπ (e := .product l body) (by rfl)
    have hlv := hG _ _ hl hop
    obtain ⟨hts, hpos⟩ := body_pos E hπ (e := .product l body) (by rfl) hl hv hlv
    have hps := elementPlaces_cv hpos
    refine ⟨fun r hr => ?_, strict_oc (gets_cv hG h hps) ho (fun vs hv' o' ho' => productOut_oc hv' ho')⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact hps r hr
  | @productNone Φ l body o hl hn =>
    have hop := cv_operand E hπ (e := .product l body) (by rfl)
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @top Φ l n os o h ho =>
    have hps : ∀ p ∈ [(⟨Φ, l⟩ : Place), ⟨Φ, n⟩], CV c A es p := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => topOut_oc hv ho')⟩
  | @first Φ l t ts rt o v hl hv h =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    have hlv := hG _ _ hl hop
    obtain ⟨f1, f2⟩ := forces_cv hG (hlv.asList hv t List.mem_cons_self) h
    refine ⟨fun r hr => ?_, f2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact f1 r hr
  | @firstEmpty Φ l v hl hv =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, OC.raise _ _ _⟩
  | @firstNone Φ l o hl hn =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @last Φ l ts t rt o v hl hv ht h =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    have hlv := hG _ _ hl hop
    obtain ⟨f1, f2⟩ := forces_cv hG (hlv.asList hv t (List.mem_of_getLast? ht)) h
    refine ⟨fun r hr => ?_, f2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact f1 r hr
  | @lastEmpty Φ l v hl hv =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, OC.raise _ _ _⟩
  | @lastNone Φ l o hl hn =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @unique Φ l ts rs os o v hl hv h ho =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    have hlv := hG _ _ hl hop
    obtain ⟨k1, k2⟩ := keys_cv E hG h (hlv.asList hv)
    refine ⟨fun r hr => ?_, strict_oc k2 ho (fun vs hv' o' ho' => keyedOut_oc hv' ho')⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact k1 r hr
  | @uniqueNone Φ l o hl hn =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @index Φ l ts rs os o v hl hv h ho =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    have hlv := hG _ _ hl hop
    obtain ⟨k1, k2⟩ := keys_cv E hG h (hlv.asList hv)
    refine ⟨fun r hr => ?_, strict_oc k2 ho (fun vs hv' o' ho' => keyedOut_oc hv' ho')⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact k1 r hr
  | @indexNone Φ l o hl hn =>
    have hop : CV c A es ⟨Φ, l⟩ := cv_part E hπ (by rfl) (by simp [Expr.parts])
    exact ⟨by simpa using hop, hG _ _ hl hop⟩
  | @lookup Φ t ks os o h ho =>
    have hps : ∀ p ∈ (⟨Φ, t⟩ : Place) :: ks.map (fun e => (⟨Φ, e⟩ : Place)), CV c A es p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact cv_part E hπ (by rfl) (by simp [Expr.parts])
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact cv_part E hπ (by rfl) (by simp [Expr.parts]; exact Or.inr hx)
    exact ⟨hps, strict_oc (gets_cv hG h hps) ho (fun vs hv o' ho' => lookupOut_oc hv ho')⟩

end BoundProof

end Lemma.Ir
