module
public import Proofs.PassedSupplied

/-! Theorem 4, provenance (`CORE.md` 12), passed on: the sources of a violation that a rule does
not raise are among those it read that 7.3 selects, in the order of 7.3, and are exactly those when
it raises none (`Provenance`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What a supplied value gives, among the sources it reads -/

theorem SupInv.mem_sel {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X) {s : Source}
    (hs : s ∈ X) : s ∈ Sources.nd ss ∨ (s ∉ ss ∧ Q s) := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  subst h1
  by_cases hm : s ∈ ss
  · left
    cases hf : s.IsFinal
    · have hnf := Sources.nd_not_final hs hf
      rw [Sources.nd_all_not_final (fun y hy => hnf y (h2 y hy))]
      exact Sources.mem_dedup.mpr hm
    · exact Sources.final_mem_nd hm hf
  · right
    refine ⟨hm, ?_⟩
    by_contra hq
    have hmem := Sources.mem_nd hs
    have : s ∈ L'.filter (fun x => decide (¬ Q x)) := List.mem_filter.mpr ⟨hmem, by simpa using hq⟩
    rw [h3 _ (fun x hx => by simpa using hx)] at this
    exact hm (List.mem_filter.mp this).1

theorem SupInv.sublist {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X)
    {p : Source → Bool} (hp : ∀ x, Q x → p x = false) : (X.filter p).Sublist (Sources.nd ss) := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  subst h1
  by_cases hF : L'.any Source.IsFinal = true
  · rw [Sources.nd_of_any hF, List.filter_filter, Sources.dedup_filter,
      h3 _ (fun x hx => by simp [hp x hx]), ← Sources.dedup_filter]
    by_cases hS : ss.any Source.IsFinal = true
    · rw [Sources.nd_of_any hS]
      exact List.monotone_filter_right _ (fun a ha => by simpa using (by simpa using ha : _ ∧ _).2)
    · have : ss.filter (fun x => p x && Source.IsFinal x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hf
        exact hS (List.any_eq_true.mpr ⟨x, hx, by simpa using (by simpa using hf : _ ∧ _).2⟩)
      rw [Sources.dedup_filter, this]
      exact List.nil_sublist _
  · have hF' : L'.any Source.IsFinal = false := by simpa using hF
    have hS : ss.any Source.IsFinal = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨x, hx, hf⟩ := List.any_eq_true.mp hany
      exact hF (List.any_eq_true.mpr ⟨x, h2 x hx, hf⟩)
    rw [Sources.nd_of_not_any hF', Sources.nd_of_not_any hS, Sources.dedup_filter, h3 _ hp,
      ← Sources.dedup_filter]
    exact List.filter_sublist

theorem SupInv.eq_sel {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X)
    (hQ : ∀ s, Q s → s.IsFinal = true) (hn : ∀ s ∈ X, ¬ Q s) : X = Sources.nd ss := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  have hL : ∀ x ∈ L', ¬ Q x := fun x hx hq =>
    hn x (h1 ▸ Sources.final_mem_nd hx (hQ x hq)) hq
  have hE : L' = ss := by
    have := h3 (fun x => decide (¬ Q x)) (fun x hx => by simpa using hx)
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hL x hx)] at this
    rw [this]
    exact List.filter_eq_self.mpr (fun x hx => by simpa using hL x (h2 x hx))
  rw [h1, hE]

/-! ## What a rule gives, among the sources it reads -/

/-- The three parts of `Provenance` that are about the sources that are passed on, for the entry `e`
and the sources `sel` that its rule selects. -/
def Passed (c : Ctx) (M : Memo) (e : Entry) (sel : List Source) : Prop :=
  (∀ s ∈ e.outcome.sources, s ∈ sel ∨ Raises c M e s) ∧
  (e.outcome.sources.filter fun s => decide (s ∈ sel ∧ ¬ Fails c M e s)).Sublist sel ∧
  ((∀ s ∈ e.outcome.sources, ¬ Fails c M e s) →
    (e.outcome.NoValue ∨ e.place.expr.Absorbing = none) → e.outcome.sources = sel)

theorem Fresh.fails {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome} {s : Source}
    (h : Fresh c M π rs s) : Fails c M ⟨π, o, rs⟩ s := ⟨h.1, h.2.1, h.2.2.1⟩

theorem passed_of_exact {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hS : ∀ s ∈ o.sources, M.Reads rs s ∨ Fresh c M π rs s)
    (hE : o.sources = π.expr.Selects (ReadSources M rs) ∨ M.sourcesOf rs = [] ∨
      (o.sources = [] ∧ ¬ o.NoValue ∧ π.expr.Absorbing ≠ none)) :
    Passed c M ⟨π, o, rs⟩ (π.expr.Selects (ReadSources M rs)) := by
  rcases hE with hE | hE | ⟨h0, h1, h2⟩
  · refine ⟨fun s hs => Or.inl (hE ▸ hs), ?_, fun _ _ => hE⟩
    show (o.sources.filter _).Sublist _
    rw [← hE]
    exact List.filter_sublist
  · have hsel : π.expr.Selects (ReadSources M rs) = [] := by
      unfold ReadSources
      rw [hE]
      exact Expr.selects_nil _
    have hnr : ∀ s, ¬ M.Reads rs s := fun s hr => by
      have := Memo.mem_sourcesOf.mpr hr
      rw [hE] at this
      simp at this
    have hF : ∀ s ∈ o.sources, Fresh c M π rs s :=
      fun s hs => (hS s hs).resolve_left (hnr s)
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      right
      obtain ⟨a, b, d, _⟩ := hF s hs
      exact ⟨a, b, d, fun r hr x hx hsx => hnr s ⟨r, hr, x, hx, hsx⟩⟩
    · rw [hsel]
      simp
    · intro hn _
      rw [hsel, List.eq_nil_iff_forall_not_mem]
      intro s hs
      exact hn s hs (hF s hs).fails
  · refine ⟨fun s hs => by simp [h0] at hs, ?_, ?_⟩
    · show (o.sources.filter _).Sublist _
      rw [h0]
      exact List.nil_sublist _
    · intro _ hg
      rcases hg with hg | hg
      · exact absurd hg h1
      · exact absurd hg h2

/-- A supplied value that is read. -/
theorem passed_supplied {c : Ctx} {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (hb : Φ.instance.argument l = none)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (h : ReadsSup c M Φ Φ.instance l m.ty m.ty rv rr o) :
    Passed c M ⟨⟨Φ, .given l fb⟩, o, rr⟩ ((⟨Φ, .given l fb⟩ : Place).expr.Selects (ReadSources M rr)) := by
  have hI := h.inv
  have hQF : ∀ s, SupQ c M Φ Φ.instance.definition l m.ty m.ty rv s →
      Fails c M ⟨⟨Φ, .given l fb⟩, o, rr⟩ s := by
    intro s hq
    refine ⟨hq.1, ?_, Or.inr ⟨hb, rv, D, m, hr, hD, hm, hq.2⟩⟩
    rcases hq.2.givenReq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
  have hQfin : ∀ s, SupQ c M Φ Φ.instance.definition l m.ty m.ty rv s → s.IsFinal = true :=
    fun s hq => Source.isFinal_of_ne hq.2.givenReq.ne_present
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases hI.mem_sel hs with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      obtain ⟨a, b, d⟩ := hQF s h2
      exact ⟨a, b, d, fun r hr' x hx hsx => h1 (Memo.mem_sourcesOf.mpr ⟨r, hr', x, hx, hsx⟩)⟩
  · exact hI.sublist (fun x hx => decide_eq_false (fun hh => hh.2 (hQF x hx)))
  · intro hn _
    exact hI.eq_sel hQfin (fun s hs hq => hn s hs (hQF s hq))

theorem Memo.sourcesOf_cons_val {M : Memo} {a : Place} {rs : List Place} {v : Value}
    (h : M a = some (.val v)) : M.sourcesOf (a :: rs) = M.sourcesOf rs := by
  rw [Memo.sourcesOf_cons]
  simp [h, Outcome.sources]

theorem ex_pass {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (hP : o.Pure) (hT : o.Tidy)
    (hss : M.sourcesOf rs = o.sources) : o.sources = π.expr.Selects (ReadSources M rs) := by
  unfold ReadSources
  rw [hss, Expr.selects_pass _ hP hT]

theorem ex_strict {M : Memo} {e : Expr} {rs : List Place} {o : Outcome} {os : List Outcome}
    {f : List Value → Option Outcome} (hsel : ∀ ss, e.Selects ss = Sources.needed ss)
    (hss : M.sourcesOf rs = os.flatMap Outcome.sources) (ho : strict os f = some o) :
    o.sources = e.Selects (ReadSources M rs) ∨ M.sourcesOf rs = [] := by
  rcases strict_sources hss ho with h | h
  · left
    unfold ReadSources
    rw [hsel]
    exact h
  · exact Or.inr h

/-- The rule of a place gives a violation whose sources are passed on (theorem 4). -/
theorem Step.passed {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hP : M.Pure) (hT : M.Tidy) (h : Step c M π rs o) :
    Passed c M ⟨π, o, rs⟩ (π.expr.Selects (ReadSources M rs)) := by
  have hS : ∀ s ∈ o.sources, M.Reads rs s ∨ Fresh c M π rs s := fun s hs => Step.sources h hs
  obtain ⟨Φ, e⟩ := π
  cases h with
  | boolean => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | number => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | text => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | self => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | apply => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | list => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | member hD hm hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hh) (hT _ _ hh) (Memo.sourcesOf_single hh)))
  | binder ht hf =>
    exact passed_of_exact hS (Or.inl (ex_pass (hf.pure hP) (hf.tidy hT) hf.sourcesOf))
  | project he hD hm hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hh) (hT _ _ hh)
      ((Memo.sourcesOf_cons_val he).trans (Memo.sourcesOf_single hh))))
  | projectNone he hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ he) (hT _ _ he) (Memo.sourcesOf_single he)))
  | givenBound hb hf =>
    exact passed_of_exact hS (Or.inl (ex_pass (hf.pure hP) (hf.tidy hT) hf.sourcesOf))
  | givenSupplied hb hD hm hq hrs => exact passed_supplied hb hD hm hq hrs
  | givenFallback hb hr hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hh) (hT _ _ hh) (Memo.sourcesOf_single hh)))
  | givenPresent hb hq => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | unit hg hsz ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      (by rw [Memo.sourcesOf_append, hg.sourcesOf, hsz.sourcesOf, ← List.flatMap_append]) ho))
  | @sizeOf _ m u _ e' oe _ hΦ hD he hh ho =>
    cases oe with
    | violation S hS' =>
      simp only [sizeOut, Option.some.injEq] at ho
      subst ho
      exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hh) (hT _ _ hh) (Memo.sourcesOf_single hh)))
    | val v => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hh)))
  | prim hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | range hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | lower hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | upper hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | within hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | and hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [(mayYet_sources hm').1]
        unfold ReadSources
        rw [hg.sourcesOf]
        rfl))
  | or hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [(mayYet_sources hm').1]
        unfold ReadSources
        rw [hg.sourcesOf]
        rfl))
  | choose hc =>
    exact passed_of_exact hS (Or.inl (ex_pass (hc.pure hP) (hc.tidy hT) hc.sourcesOf))
  | violate hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | append hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | map hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | mapNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | filter hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | filterNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | sort hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | sortNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | find hl hva hfd =>
    rcases hfd.sourcesOf with h1 | h1
    · exact passed_of_exact hS (Or.inl (ex_pass (hfd.pure hP) (hfd.tidy hT)
        ((Memo.sourcesOf_cons_val hl).trans h1)))
    · exact passed_of_exact hS (Or.inr (Or.inl ((Memo.sourcesOf_cons_val hl).trans h1)))
  | findNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | any hl _ hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [(mayYet_sources hm').1]
        unfold ReadSources
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        rfl))
  | anyNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | all hl _ hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [(mayYet_sources hm').1]
        unfold ReadSources
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        rfl))
  | allNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | sum hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | sumNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | product hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | productNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | top hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))
  | first hl _ hfd =>
    exact passed_of_exact hS (Or.inl (ex_pass (hfd.pure hP) (hfd.tidy hT)
      ((Memo.sourcesOf_cons_val hl).trans hfd.sourcesOf)))
  | firstEmpty hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | firstNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | last hl _ ht hfd =>
    exact passed_of_exact hS (Or.inl (ex_pass (hfd.pure hP) (hfd.tidy hT)
      ((Memo.sourcesOf_cons_val hl).trans hfd.sourcesOf)))
  | lastEmpty hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | lastNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | unique hl _ hk ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hk.sourcesOf) ho))
  | uniqueNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | index hl _ hk ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl)
      ((Memo.sourcesOf_cons_val hl).trans hk.sourcesOf) ho))
  | indexNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hP _ _ hl) (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | lookup hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict (fun _ => rfl) hg.sourcesOf ho))

end Lemma.Ir
