module
public import Proofs.RecursiveRowDescent
public import Proofs.QueryStepFacts
public import Specification.Ir.QueryWorld

/-! The instances at a made path: two memos
whose reads are outcomes of the widening world find the same instance at a path that the request
makes, by the same places, with the same outcomes there (`instanceAt_pin`). An application place
has one outcome, the instance its rule makes, and a list of rows that the request gives has one
list outcome, its rows: its `given` has no argument and its value may not change, as its key has no
position `0` and the request supplies it. So a `present` violation never stands at a place on such
a path, and reading a supplied value merges in two runs. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

open QuerySimGiven

/-- What an application place may be in the world is the instance that its rule makes. -/
theorem apply_invC {w : World} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    {j : Instance} (h : MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst j))) :
    j = .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)) := by
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | apply => rfl
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | free _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | split _ _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | unknown _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact absurd rfl ((hv _ rfl).ne_inst j)
  | changing hb _ _ => simp [Expr.bodyOp?] at hb

/-- The only lists that a `given` whose request gives rows may be in the widening world are the
rows: a key the request supplies is not one the world may yet supply, and rows name no unit. -/
theorem rows_invC {c : Ctx} {A : Annotations} (hS : Setup c A)
    {Ch : Place → Prop} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {n : Nat} {D : Definition} {m : MemberDecl} {o : Outcome} {v : Value}
    (h : MayOut (Ctx.wideningCh c Ch) ⟨Φ, .given l fb⟩ o) (ho : o = .val v)
    (hb : Φ.instance.argument l = none)
    (hr : c.req (Φ.keyOf l) = some (.rows n))
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hv : v.asList? ≠ none) :
    ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      v = .list (rowsOf c.prog dd Φ.instance l n) := by
  have hr' : c.req (Φ.instance.path ++ [.label l]) = some (.rows n) := hr
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenSupplied _ hD' hm' hr'' hsup =>
        change c.prog.definitions[Φ.instance.definition]? = some _ at hD'
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        change c.req _ = _ at hr''
        rw [hr'] at hr''
        cases hr''
        rcases ReadsSup.rows_cases hsup with h1 | ⟨dd, hT, h2⟩
        · rw [h1] at ho; exact absurd ho raise_ne_val
        · rw [h2] at ho
          cases ho
          exact ⟨dd, hT, rfl⟩
      | givenFallback _ hr'' _ =>
        change c.req _ = _ at hr''
        rw [hr'] at hr''; cases hr''
      | givenPresent _ hr'' =>
        change c.req _ = _ at hr''
        rw [hr'] at hr''; cases hr''
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    | supplied _ hD' hm' hs _ =>
      exfalso
      change c.prog.definitions[Φ.instance.definition]? = some _ at hD'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rcases hs with ⟨k, hk, hok⟩ | ⟨rv, f, hr'', -, hf, -⟩
      · have h0 := no_zero_of_req hS.intake (k := Φ.keyOf l) (by rw [hr]; simp)
        rw [Key.eq_of_matches h0 hk] at hok
        have hn : c.req (Φ.keyOf l) = none := hok.1
        rw [hn] at hr
        cases hr
      · change c.req _ = _ at hr''
        rw [hr] at hr''
        cases hr''
        cases hf
    | openReads => exact absurd ho raise_ne_val
  | free _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | split _ _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | opened _ _ _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | unknown _ hv' => exact absurd (hv' v ho).asList_none hv
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb _ _ => simp [Expr.bodyOp?] at hb

/-- The sealed labels account for all inherited row arguments. -/
theorem row_open {c : Ctx} {p : Key} {i : Instance} {l d j : Nat}
    {D : Definition} {m : MemberDecl} (hd : c.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) (hp : i.path = p) (site : c.evidence.site p = some i.definition) :
    ∀ x, ¬ c.evidence.Sealed (p ++ [.label l, .position j]) x →
      (c.prog.rowInstance i l d j).argument x = none := by
  subst p
  intro x hn
  by_contra h
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨_, _, mem, _, _⟩ := RecursiveRows.row_argument_inv hd hm ht
  exact hn (RecursiveRows.row_sealed (r := d) (j := j) hd hm site mem)

/-- The two runs find the same instance by the same places with the same outcomes; and the
instance is at the site of its path, and no argument binds a member that no application seals. -/
theorem instanceAt_pin_aux {c : Ctx} {A : Annotations} (hS : Setup c A)
    (Ch : Place → Prop) {M₁ M₂ : Memo} {q : Key} {i₁ : Instance} {r₁ : List Place}
    (h₁ : InstanceAt c M₁ q i₁ r₁) :
    ∀ {i₂ : Instance} {r₂ : List Place}, InstanceAt c M₂ q i₂ r₂ → c.PathMade q →
      (∀ r ∈ r₁, ∀ x, M₁ r = some x → MayOut (Ctx.wideningCh c Ch) r x) →
      (∀ r ∈ r₂, ∀ x, M₂ r = some x → MayOut (Ctx.wideningCh c Ch) r x) →
      i₁ = i₂ ∧ r₁ = r₂ ∧ M₁.EqOn M₂ r₁ ∧ c.evidence.site q = some i₁.definition ∧
        ∀ l, ¬ c.evidence.Sealed q l → i₁.argument l = none := by
  induction h₁ with
  | root hq =>
    intro i₂ r₂ h₂ _ _ _
    subst hq
    cases h₂ with
    | root _ =>
      exact ⟨rfl, rfl, Memo.EqOn.nil, (Ctx.sitesRight _ [] _).mpr Site.root,
        fun l _ => by simp [Instance.argument, Instance.arguments]⟩
    | app _ _ _ _ hq' => simp at hq'
    | row _ _ _ _ _ _ _ hq' => simp at hq'
  | @app q p i j n l e rs hi he hj hp hq ihi =>
    intro i₂ r₂ h₂ hmade hv₁ hv₂
    subst hq
    cases h₂ with
    | root hq' => simp at hq'
    | row _ _ _ _ _ _ _ hq' =>
      have := congrArg List.reverse hq'
      simp at this
    | @app q' p₂ i₂' j₂ n₂ l₂ e₂ rs₂ hi₂ he₂ hj₂ hp₂ hq₂ =>
      obtain ⟨hpp, hnn⟩ := List.append_inj' hq₂ (by simp)
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at hnn
      subst hpp hnn
      obtain ⟨hii, hrs, heq, hsite, -⟩ := ihi hi₂ (pathMade_prefix hmade rfl)
        (fun r hr => hv₁ r (List.mem_append_left _ hr))
        (fun r hr => hv₂ r (List.mem_append_left _ hr))
      subst hii hrs
      rw [he] at he₂
      simp only [Option.some.injEq, Prod.mk.injEq] at he₂
      obtain ⟨rfl, rfl⟩ := he₂
      obtain ⟨f, args, rfl⟩ := application_apply he
      have hjeq := apply_invC (hv₁ _ (by simp) _ hj)
      have hjeq₂ := apply_invC (hv₂ _ (by simp) _ hj₂)
      have hjj : j = i₂ := hjeq.trans hjeq₂.symm
      subst hjj
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact heq r hr
        · simp only [List.mem_singleton] at hr
          subst hr
          rw [hj, hj₂]
      · rw [hjeq]
        exact (Ctx.sitesRight _ _ _).mpr (Site.app ((Ctx.sitesRight _ _ _).mp hsite) ⟨l, he⟩)
      · intro l' hns
        rw [hjeq]
        by_contra hne
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨a, ha1, -⟩ := Option.map_eq_some_iff.mp ht
        have hmem := List.mem_of_find?_eq_some ha1
        have hl : a.1 = l' := by simpa using List.find?_some ha1
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hmem
        exact hns (Or.inl ⟨p, i.definition, n, f, args, rfl, hsite, ⟨l, he⟩,
          List.mem_map.mpr ⟨a', ha', hl⟩⟩)
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ihi =>
    intro i₂ r₂ h₂ hmade hv₁ hv₂
    subst hq
    cases h₂ with
    | root hq' => simp at hq'
    | app _ _ _ _ hq' =>
      have := congrArg List.reverse hq'
      simp at this
    | @row q' p₂ i₂' r₂' l₂ k₂ D₂ m₂ ts₂ t₂ rs₂ rt₂ hi₂ hD₂ hmm₂ hm₂ ht₂ hf₂ hp₂ hq₂ =>
      obtain ⟨hpp, hll⟩ := List.append_inj' hq₂ (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true]
        at hll
      obtain ⟨rfl, hkk⟩ := hll
      have hkk' : k = k₂ := by omega
      subst hpp hkk'
      obtain ⟨hii, hrs, heq, hsite, hargs⟩ := ihi hi₂ (pathMade_prefix hmade rfl)
        (fun x hx => hv₁ x (by simp [hx]))
        (fun x hx => hv₂ x (by simp [hx]))
      subst hii hrs
      rw [hD] at hD₂
      cases hD₂
      rw [hmm] at hmm₂
      cases hmm₂
      obtain ⟨n, hn, -, hkn⟩ := hmade p l (k + 1) [] (by simp)
      have hpath : i.path = p := Lemma.Ir.InstanceAt.path_eq hi
      obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -, hseal⟩ :=
        hS.intake.1 _ (by rw [hn]; simp)
      obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
      subst hpp hl
      rw [hsite] at hs'
      cases hs'
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hm'
      cases hm'
      obtain ⟨fb, hfb⟩ := given_label hS.planned hD hmm hg
      have hb : i.argument l = none := hargs l hseal
      have hkey : c.req ((i.frame l).keyOf l) = some (.rows n) := by
        show c.req (i.path ++ [.label l]) = _
        rw [hpath]; exact hn
      have hm₁ := hv₁ _ (by simp) _ hm
      have hm₂' := hv₂ _ (by simp) _ hm₂
      rw [hfb] at hm₁ hm₂'
      obtain ⟨dd, hT, hts⟩ := rows_invC hS hm₁ rfl hb hkey hD hmm (by simp [Value.asList?])
      obtain ⟨dd₂, hT₂, hts₂⟩ := rows_invC hS hm₂' rfl hb hkey hD hmm (by simp [Value.asList?])
      simp only [Value.list.injEq] at hts hts₂
      have hdd : dd = dd₂ := by
        rcases hT with hT | hT <;> rcases hT₂ with hT₂ | hT₂ <;> rw [hT] at hT₂ <;>
          simp_all
      subst hdd
      have htt : ts = ts₂ := hts.trans hts₂.symm
      subst htt
      rw [ht] at ht₂
      cases ht₂
      have ht' : t = .ready (.inst (c.prog.rowInstance i l dd (k + 1))) := by
        rw [hts] at ht
        simp only [rowsOf, List.getElem?_map, List.getElem?_range (by omega : k < n),
          Option.map_some, Option.some.injEq] at ht
        exact ht.symm
      subst ht'
      cases hf
      cases hf₂
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · exact heq x hx
        · subst hx
          rw [hm, hm₂]
      · exact (Ctx.sitesRight _ _ _).mpr (Site.row ((Ctx.sitesRight _ _ _).mp hsite) hD hmm hg hT
          (by omega))
      · exact row_open hD hmm hpath hsite

/-- **Instances at a made path are pinned**: two memos whose reads are outcomes of the widening
world find the same instance at a path the request makes, by the same places, with the same
outcomes there. -/
theorem instanceAt_pin {c : Ctx} {A : Annotations} (hS : Setup c A) (Ch : Place → Prop)
    {M₁ M₂ : Memo} {q : Key} {i₁ i₂ : Instance} {r₁ r₂ : List Place}
    (h₁ : InstanceAt c M₁ q i₁ r₁) (h₂ : InstanceAt c M₂ q i₂ r₂) (hq : c.PathMade q)
    (hv₁ : ∀ r ∈ r₁, ∀ x, M₁ r = some x → MayOut (Ctx.wideningCh c Ch) r x)
    (hv₂ : ∀ r ∈ r₂, ∀ x, M₂ r = some x → MayOut (Ctx.wideningCh c Ch) r x) :
    i₁ = i₂ ∧ r₁ = r₂ ∧ M₁.EqOn M₂ r₁ :=
  have h := instanceAt_pin_aux hS Ch h₁ h₂ hq hv₁ hv₂
  ⟨h.1, h.2.1, h.2.2.1⟩

end QueryTwo

end QueryDepthW

end Lemma.Ir
