module
public import Proofs.PassedSupplied

/-! Theorem 4, provenance, passed on: the sources of a violation that a rule does
not fail on are among those it read, in their order, and are exactly those when it fails on none
(`Provenance`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What a supplied value gives, among the sources it reads -/

theorem SupInv.mem_sel {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X) {s : Source}
    (hs : s ∈ X) : s ∈ Sources.dedup ss ∨ (s ∉ ss ∧ Q s) := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  subst h1
  by_cases hm : s ∈ ss
  · exact Or.inl (Sources.mem_dedup.mpr hm)
  · right
    refine ⟨hm, ?_⟩
    by_contra hq
    have hmem := Sources.mem_dedup.mp hs
    have : s ∈ L'.filter (fun x => decide (¬ Q x)) := List.mem_filter.mpr ⟨hmem, by simpa using hq⟩
    rw [h3 _ (fun x hx => by simpa using hx)] at this
    exact hm (List.mem_filter.mp this).1

theorem SupInv.sublist {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X)
    {p : Source → Bool} (hp : ∀ x, Q x → p x = false) : (X.filter p).Sublist (Sources.dedup ss) := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  subst h1
  rw [Sources.dedup_filter, h3 _ hp, ← Sources.dedup_filter]
  exact List.filter_sublist

theorem SupInv.eq_sel {Q : Source → Prop} {ss X : List Source} (hI : SupInv Q ss X)
    (hn : ∀ s ∈ X, ¬ Q s) : X = Sources.dedup ss := by
  obtain ⟨L', h1, h2, h3⟩ := hI
  have hL : ∀ x ∈ L', ¬ Q x := fun x hx hq =>
    hn x (h1 ▸ Sources.mem_dedup.mpr hx) hq
  have hE : L' = ss := by
    have := h3 (fun x => decide (¬ Q x)) (fun x hx => by simpa using hx)
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hL x hx)] at this
    rw [this]
    exact List.filter_eq_self.mpr (fun x hx => by simpa using hL x (h2 x hx))
  rw [h1, hE]

/-! ## What a rule gives, among the sources it reads -/

/-- The three parts of `Provenance` that are about the sources that are passed on, for the entry `e`
and the sources `sel` that its rule read. -/
def Passed (c : Ctx) (M : Memo) (e : Entry) (sel : List Source) : Prop :=
  (∀ s ∈ e.outcome.sources, s ∈ sel ∨ Fails c M e s) ∧
  (e.outcome.sources.filter fun s => decide (¬ Fails c M e s)).Sublist sel ∧
  ((∀ s ∈ e.outcome.sources, ¬ Fails c M e s) →
    (e.outcome.NoValue ∨ e.place.expr.Absorbing = none) → e.outcome.sources = sel)

theorem Fresh.fails {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome} {s : Source}
    (h : Fresh c M π rs s) : Fails c M ⟨π, o, rs⟩ s := ⟨h.1, h.2.1, h.2.2.1⟩

theorem passed_of_exact {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hS : ∀ s ∈ o.sources, M.Reads rs s ∨ Fresh c M π rs s)
    (hE : o.sources = ReadSources M rs ∨ M.sourcesOf rs = [] ∨
      (o.sources = [] ∧ ¬ o.NoValue ∧ π.expr.Absorbing ≠ none)) :
    Passed c M ⟨π, o, rs⟩ (ReadSources M rs) := by
  rcases hE with hE | hE | ⟨h0, h1, h2⟩
  · refine ⟨fun s hs => Or.inl (hE ▸ hs), ?_, fun _ _ => hE⟩
    show (o.sources.filter _).Sublist _
    rw [← hE]
    exact List.filter_sublist
  · have hsel : ReadSources M rs = [] := by
      unfold ReadSources
      rw [hE]
      exact Sources.dedup_nil
    have hnr : ∀ s, ¬ M.Reads rs s := fun s hr => by
      have := Memo.mem_sourcesOf.mpr hr
      rw [hE] at this
      simp at this
    have hF : ∀ s ∈ o.sources, Fresh c M π rs s :=
      fun s hs => (hS s hs).resolve_left (hnr s)
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      exact Or.inr (hF s hs).fails
    · rw [hsel]
      have : o.sources.filter (fun s => decide (¬ Fails c M ⟨π, o, rs⟩ s)) = [] :=
        List.filter_eq_nil_iff.mpr fun s hs => by simpa using (hF s hs).fails
      rw [this]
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
    Passed c M ⟨⟨Φ, .given l fb⟩, o, rr⟩ (ReadSources M rr) := by
  have hI := h.inv
  have hQF : ∀ s, SupQ c M Φ Φ.instance.definition l m.ty m.ty rv s →
      Fails c M ⟨⟨Φ, .given l fb⟩, o, rr⟩ s := by
    intro s hq
    refine ⟨hq.1, ?_, Or.inr ⟨hb, rv, D, m, hr, hD, hm, hq.2⟩⟩
    rcases hq.2.givenReq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases hI.mem_sel hs with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (hQF s h2)
  · exact hI.sublist (fun x hx => decide_eq_false (fun hh => hh (hQF x hx)))
  · intro hn _
    exact hI.eq_sel (fun s hs hq => hn s hs (hQF s hq))

theorem Memo.sourcesOf_cons_val {M : Memo} {a : Place} {rs : List Place} {v : Value}
    (h : M a = some (.val v)) : M.sourcesOf (a :: rs) = M.sourcesOf rs := by
  rw [Memo.sourcesOf_cons]
  simp [h, Outcome.sources]

theorem ex_pass {M : Memo} {rs : List Place} {o : Outcome} (hT : o.Tidy)
    (hss : M.sourcesOf rs = o.sources) : o.sources = ReadSources M rs := by
  unfold ReadSources
  rw [hss, Sources.dedup_of_nodup hT]

theorem ex_strict {M : Memo} {rs : List Place} {o : Outcome} {os : List Outcome}
    {f : List Value → Option Outcome}
    (hss : M.sourcesOf rs = os.flatMap Outcome.sources) (ho : strict os f = some o) :
    o.sources = ReadSources M rs ∨ M.sourcesOf rs = [] := by
  rcases strict_sources hss ho with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The rule of a place gives a violation whose sources are passed on (theorem 4). -/
theorem Step.passed {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hT : M.Tidy) (h : Step c M π rs o) :
    Passed c M ⟨π, o, rs⟩ (ReadSources M rs) := by
  have hS : ∀ s ∈ o.sources, M.Reads rs s ∨ Fresh c M π rs s := fun s hs => Step.sources h hs
  obtain ⟨Φ, e⟩ := π
  cases h with
  | isVeto read =>
    apply passed_of_exact hS
    unfold Outcome.inspectVeto
    split
    · exact .inr (.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩)
    · exact .inl (ex_pass (hT _ _ read) (Memo.sourcesOf_single read))
  | boolean => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | number => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | text => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | self => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | apply => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | list => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | name hD hm hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hh) (Memo.sourcesOf_single hh)))
  | binder ht hf =>
    exact passed_of_exact hS (Or.inl (ex_pass (hf.tidy hT) hf.sourcesOf))
  | project he hD hm hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hh)
      ((Memo.sourcesOf_cons_val he).trans (Memo.sourcesOf_single hh))))
  | projectNone he hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ he) (Memo.sourcesOf_single he)))
  | givenBound hb hf =>
    exact passed_of_exact hS (Or.inl (ex_pass (hf.tidy hT) hf.sourcesOf))
  | givenSupplied hb hD hm hq hrs => exact passed_supplied hb hD hm hq hrs
  | givenFallback hb hr hh =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hh) (Memo.sourcesOf_single hh)))
  | givenPresent hb hq => exact passed_of_exact hS (Or.inr (Or.inl rfl))
  | unit hg hsz ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      (by rw [Memo.sourcesOf_append, hg.sourcesOf, hsz.sourcesOf, ← List.flatMap_append]) ho))
  | @sizeOf _ m u _ e' oe _ hΦ hD he hh ho =>
    cases oe with
    | violation S hS' =>
      simp only [sizeOut, Option.some.injEq] at ho
      subst ho
      exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hh) (Memo.sourcesOf_single hh)))
    | val v => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hh)))
  | prim hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | range hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | lower hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | upper hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | member hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | and hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [Outcome.combined_sources hm']
        unfold ReadSources
        rw [hg.sourcesOf]))
  | or hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [Outcome.combined_sources hm']
        unfold ReadSources
        rw [hg.sourcesOf]))
  | choose hc =>
    exact passed_of_exact hS (Or.inl (ex_pass (hc.tidy hT) hc.sourcesOf))
  | violate hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | append hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | map hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | mapNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | filter hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | filterNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | sort hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | sortNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | find hl hva hfd =>
    rcases hfd.sourcesOf with h1 | h1
    · exact passed_of_exact hS (Or.inl (ex_pass (hfd.tidy hT)
        ((Memo.sourcesOf_cons_val hl).trans h1)))
    · exact passed_of_exact hS (Or.inr (Or.inl ((Memo.sourcesOf_cons_val hl).trans h1)))
  | findNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | any hl _ hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [Outcome.combined_sources hm']
        unfold ReadSources
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]))
  | anyNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | all hl _ hg ho =>
    rcases junction_cases ho with ⟨rfl, _⟩ | ⟨rfl, _, hall⟩ | ⟨hm', _, _⟩
    · exact passed_of_exact hS (Or.inr (Or.inr ⟨rfl, fun hn => hn _ rfl, by simp [Expr.Absorbing]⟩))
    · exact passed_of_exact hS (Or.inr (Or.inl (by
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]
        exact Outcome.all_val_sources hall)))
    · exact passed_of_exact hS (Or.inl (by
        rw [Outcome.combined_sources hm']
        unfold ReadSources
        rw [Memo.sourcesOf_cons_val hl, hg.sourcesOf]))
  | allNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | sum hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | sumNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | product hl _ hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hg.sourcesOf) ho))
  | productNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | top hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))
  | first hl _ hfd =>
    exact passed_of_exact hS (Or.inl (ex_pass (hfd.tidy hT)
      ((Memo.sourcesOf_cons_val hl).trans hfd.sourcesOf)))
  | firstEmpty hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | firstNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | last hl _ ht hfd =>
    exact passed_of_exact hS (Or.inl (ex_pass (hfd.tidy hT)
      ((Memo.sourcesOf_cons_val hl).trans hfd.sourcesOf)))
  | lastEmpty hl _ => exact passed_of_exact hS (Or.inr (Or.inl (Memo.sourcesOf_val hl)))
  | lastNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | unique hl _ hk ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hk.sourcesOf) ho))
  | uniqueNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | index hl _ hk ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict
      ((Memo.sourcesOf_cons_val hl).trans hk.sourcesOf) ho))
  | indexNone hl hn =>
    exact passed_of_exact hS (Or.inl (ex_pass (hT _ _ hl) (Memo.sourcesOf_single hl)))
  | lookup hg ho =>
    exact passed_of_exact hS (Or.imp_right Or.inl (ex_strict hg.sourcesOf ho))

end Lemma.Ir
