module
public import Proofs.Bounds.ListForms
public import Proofs.Steps.ListsBSort

/-! List lengths grow only at append. Every other collection step either
starts within the request and literal bound or preserves a read bound. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Link Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Ir.QueryDepthW.Family

variable {c : Ctx} {A : Annotations} {π : Place} {M : Memo} {rs : List Place}
  {v : Value} {ts : List Thunk} {n : Nat}

private theorem list_not_elem (setup : Setup c A)
    (good : GoodP (RKA.w0 c) A π) (out : MayOut (RKA.w0 c) π (.val v))
    (hv : v.asList? = some ts) : ¬ ElemExpr π.expr := by
  intro elem
  have nr : ¬ v.Rigid := fun h => by rw [h.asList_none] at hv; contradiction
  obtain ⟨d,Γ,ops,a,_,occ,frame,_⟩ := tiedW_least good.inv.1
  obtain ⟨T,ht⟩ := infra.occTyped c A d Γ π.expr a setup occ.toOcc (elemExpr_not_sizeOf elem)
  obtain ⟨T',sub,hp⟩ := Typed.principal ht
  obtain ⟨E,rfl⟩ := elemExpr_typed elem (occ_scope_elem occ.toOcc) hp
  obtain ⟨E',rfl⟩ := sub_elem sub
  have hn := valTyW_elem_asList (TS.mayOut_ok (TS.hyp_widening setup _) out v rfl nr d Γ a
    ⟨occ.toOcc,frame⟩ _ ht)
  rw [hn] at hv
  contradiction

private theorem argument_not_ready {i : Instance} {l : Nat}
    (good : GoodI (RKA.w0 c) A i) (arg : i.argument l = some (.ready v)) : False := by
  cases good with
  | mk _ _ _ args => cases args _ (RKP.argument_mem arg)

noncomputable def baseRows (c : Ctx) : Nat :=
  max c.prog.mostParts (c.mostOfValues suppliedLength)

private theorem append_limit {a b : Value}
    (h : appendOut [a,b] = some (.val v)) (hv : v.asList? = some ts)
    (ha : ∀ xs, a.asList? = some xs → 2 * xs.length ≤ n)
    (hb : ∀ ys, b.asList? = some ys → 2 * ys.length ≤ n) : ts.length ≤ n := by
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys,hy,h⟩ := Option.map_eq_some_iff.mp h
  cases h
  simp only [Value.asList?, Option.some.injEq] at hv
  subst hv
  rw [List.length_append]
  have := ha _ hx
  have := hb _ hy
  omega

private theorem top_limit {Φ : Frame} {a b : Value}
    (h : topOut c Φ [a,b] = some (.val v)) (hv : v.asList? = some ts)
    (ha : ∀ xs, a.asList? = some xs → xs.length ≤ n) : ts.length ≤ n := by
  cases b <;> simp only [topOut, reduceCtorEq] at h
  obtain ⟨xs,hx,h⟩ := Option.map_eq_some_iff.mp h
  split_ifs at h
  · cases h
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    rw [List.length_take]
    exact (min_le_right _ _).trans (ha _ hx)
  · exact absurd h (TS.raise_not_val _ _ _ v)

/-- A list step preserves its budget provided that each operand of append
fits half of it. The premise concerns just the reads of this step. -/
theorem step_list_limit (setup : Setup c A)
    (good : GoodP (RKA.w0 c) A π) (out : MayOut (RKA.w0 c) π (.val v))
    (step : Step c M π rs (.val v)) (hv : v.asList? = some ts)
    (base : baseRows c ≤ n)
    (reads : ∀ {ρ u xs}, ρ ∈ rs → M ρ = some (.val u) → u.asList? = some xs →
      xs.length ≤ n)
    (half : ∀ {a b ρ u xs}, π.expr = .append a b → ρ ∈ rs →
      M ρ = some (.val u) → u.asList? = some xs → 2 * xs.length ≤ n) : ts.length ≤ n := by
  have scalar := list_not_elem setup good out hv
  obtain ⟨_,_,_,occ⟩ := Works.good_occR good
  have parts : π.expr.parts.length ≤ n :=
    (Program.parts_le (Works.occR_hasExpr occ)).trans ((le_max_left _ _).trans base)
  clear occ out
  generalize ho : Outcome.val v = o at step
  cases step with
  | «name» _ _ got | givenFallback _ _ got | project _ _ _ got =>
    subst ho
    exact reads (by simp) got hv
  | projectNone _ hn | mapNone _ hn | filterNone _ hn | sortNone _ hn | indexNone _ hn =>
    exact absurd ho.symm (hn v)
  | givenBound hb h =>
    cases h with
    | ready => exact (argument_not_ready (RKR.goodF_inst good.inv.2) hb).elim
    | pending got =>
      subst ho
      exact reads (by simp) got hv
  | givenSupplied _ _ _ hr h =>
    subst ho
    rw [supplied_length h hv]
    exact (Ctx.le_values setup.intake.finite suppliedLength hr).trans ((le_max_right _ _).trans base)
  | givenPresent => exact absurd ho.symm (TS.raise_not_val _ _ _ v)
  | sizeOf _ _ _ _ h =>
    subst ho
    rw [sizeOut_noList h] at hv
    contradiction
  | choose h =>
    subst ho
    rcases chooses_out h with ⟨q,hq,got,_⟩ | hn
    · exact reads hq got hv
    · exact absurd rfl (hn v)
  | violate _ h =>
    subst ho
    obtain ⟨vs,_,hf⟩ := strict_val_of h
    exact absurd (Option.some.inj hf) (TS.raise_not_val _ _ _ v)
  | list =>
    cases ho
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    rw [List.length_map]
    exact parts
  | append h hs | top h hs =>
    subst ho
    obtain ⟨x,y,rfl,hx,hy⟩ := gets_pair h
    obtain ⟨vs,hvs,hf⟩ := strict_val_of hs
    obtain ⟨a,b,rfl,rfl,rfl⟩ := mapM_value_two hvs
    first
      | exact append_limit hf hv (fun _ => half rfl (by simp) hx) (fun _ => half rfl (by simp) hy)
      | exact top_limit hf hv (fun _ => reads (by simp) hx)
  | map hl ha =>
    cases ho
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    rw [List.length_mapIdx]
    exact reads (by simp) hl ha
  | filter hl ha _ hs | sort hl ha _ hs =>
    subst ho
    obtain ⟨vs,_,hf⟩ := strict_val_of hs
    simp only [Option.some.injEq,Outcome.val.injEq] at hf
    subst hf
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    refine le_trans ?_ (reads List.mem_cons_self hl ha)
    first
      | exact lb_sortThunks_length _ _ _
      | unfold keep
        refine (List.length_filterMap_le _ _).trans ?_
        rw [List.length_zip]
        exact min_le_left _ _
  | index hl ha h hs =>
    subst ho
    rw [indexed_length h hs hv]
    exact reads List.mem_cons_self hl ha
  | _ => exact absurd trivial scalar

end Lemma.Machine
