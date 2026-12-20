module
public import Proofs.FiniteEvaluation
public import Proofs.PlacedLaw

/-! Sweeps and total answers agree on their entire domains. Following an
instance, a lazy list or a read never needs an estimate of the answer size. -/

@[expose] public section

namespace Lemma.Ir

open Execution

variable {M : Memo} {c : Ctx} {es fs : List Entry}

theorem agree_answers (h : IsAnswer c es) (g : IsAnswer c fs) :
    (Memo.ofEntries es).Agree (Memo.ofEntries fs) := by
  intro π a b ha hb
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hb
  have ep : e.place = π := by simpa using List.find?_some he
  have fp : f.place = π := by simpa using List.find?_some hf
  exact (determinism c es fs h g e (List.mem_of_find?_eq_some he) f
    (List.mem_of_find?_eq_some hf) (ep.trans fp.symm)).1

private theorem lookup (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    {π : Place} (found : HasEntry fs π) {o : Outcome} (he : M π = some o) :
    Memo.ofEntries fs π = some o := by
  obtain ⟨e,hm,rfl⟩ := found
  have hf := Memo.ofEntries_of_mem g.1 hm
  exact (h.eq he hf).symm ▸ hf

mutual
theorem SweepLaw.transport (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    (cover : ∀ π, Swept c M π → Swept c (Memo.ofEntries fs) π → HasEntry fs π)
    {π : Place} (hp : Swept c M π) : Swept c (Memo.ofEntries fs) π :=
  match π, hp with
  | _, .root hr => .root hr
  | _, .list hπ hv ht he =>
    have h1 := SweepLaw.transport h g cover hπ
    .list h1 (lookup h g (cover _ hπ h1) hv) ht he
  | _, .inst hπ hv hj hd hm =>
    .inst (SweepLaw.transport h g cover hπ) (SweepLaw.value h g cover hv) hj hd hm

theorem SweepLaw.value (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    (cover : ∀ π, Swept c M π → Swept c (Memo.ofEntries fs) π → HasEntry fs π)
    {v : Value} (hv : SweptValue c M v) : SweptValue c (Memo.ofEntries fs) v :=
  match v, hv with
  | _, .place hp ho =>
    have h1 := SweepLaw.transport h g cover hp
    .place h1 (lookup h g (cover _ hp h1) ho)
  | _, .ready hp ht hr => .ready (SweepLaw.value h g cover hp) ht hr
  | _, .row hp hr => .row (SweepLaw.value h g cover hp) hr
end

theorem SweepLaw.subset (h : SweepLaw c es) (g : SweepLaw c fs) : es ⊆ fs :=
  subset_of_coverage h.1 g.1 h.2.2 fun π hp => g.2.1 π (SweepLaw.transport (agree_answers h.1 g.1) g.1 (fun π _ => g.2.1 π) hp)

theorem SweepLaw.in_total (h : SweepLaw c es) (g : TotalLaw c fs) : es ⊆ fs := by
  have cover : ∀ π, Swept c (Memo.ofEntries fs) π → HasEntry fs π :=
    fun π hp => g.2.1 π (swept_placedIn hp).placed
  exact subset_of_coverage h.1 g.1 h.2.2 fun π hp =>
    cover π (SweepLaw.transport (agree_answers h.1 g.1) g.1 (fun π _ => cover π) hp)

theorem SweepLaw.unique (h : SweepLaw c es) (g : SweepLaw c fs) : ∀ e, e ∈ es ↔ e ∈ fs :=
  fun _ => ⟨fun he => h.subset g he, fun he => g.subset h he⟩

private theorem transferRead (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    (cover : ∀ π, Placed c M π → Placed c (Memo.ofEntries fs) π → HasEntry fs π)
    {π ρ : Place} (src : Placed c M π) (hp : Placed c (Memo.ofEntries fs) π)
    (hr : MayRead c M π ρ) : MayRead c (Memo.ofEntries fs) π ρ := by
  cases hr with
  | part ht => exact .part ht
  | element hb hl hv ht =>
    exact .element hb (lookup h g (cover _ (.read src (.part (by
      simp [Expr.framedParts, hb]))) (.read hp (.part (by simp [Expr.framedParts, hb])))) hl) hv ht
  | read step mem =>
    obtain ⟨e,he,rfl⟩ := cover _ src hp
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    have hs := step_full g hi
    exact .read hs ((Step.det h step hs).1 ▸ mem)

mutual
theorem TotalLaw.transport (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    (cover : ∀ π, Placed c M π → Placed c (Memo.ofEntries fs) π → HasEntry fs π)
    {π : Place} (hp : Placed c M π) : Placed c (Memo.ofEntries fs) π :=
  match π, hp with
  | _, .root hr => .root hr
  | _, .read hπ hr =>
    have h1 := TotalLaw.transport h g cover hπ
    .read h1 (transferRead h g cover hπ h1 hr)
  | _, .list hπ hv ht he =>
    have h1 := TotalLaw.transport h g cover hπ
    .list h1 (lookup h g (cover _ hπ h1) hv) ht he
  | _, .inst hv hj hd hm => .inst (TotalLaw.value h g cover hv) hj hd hm
  | _, .size hv hj hd ht hr => .size (TotalLaw.value h g cover hv) hj hd ht hr

theorem TotalLaw.value (h : M.Agree (Memo.ofEntries fs)) (g : IsAnswer c fs)
    (cover : ∀ π, Placed c M π → Placed c (Memo.ofEntries fs) π → HasEntry fs π)
    {v : Value} (hv : PlacedValue c M v) : PlacedValue c (Memo.ofEntries fs) v :=
  match v, hv with
  | _, .place hp ho =>
    have h1 := TotalLaw.transport h g cover hp
    .place h1 (lookup h g (cover _ hp h1) ho)
  | _, .ready hp ht hr => .ready (TotalLaw.value h g cover hp) ht hr
  | _, .row hp hr => .row (TotalLaw.value h g cover hp) hr
end

theorem TotalLaw.subset (h : TotalLaw c es) (g : TotalLaw c fs) : es ⊆ fs :=
  fun e he => entry_mem h.1 g.1 e he (g.2.1 _ (TotalLaw.transport (agree_answers h.1 g.1) g.1 (fun π _ => g.2.1 π) (h.2.2 e he)))

theorem TotalLaw.unique (h : TotalLaw c es) (g : TotalLaw c fs) : ∀ e, e ∈ es ↔ e ∈ fs :=
  fun _ => ⟨fun he => h.subset g he, fun he => g.subset h he⟩

end Lemma.Ir

namespace Lemma.Ir

variable {c : Ctx} {G M : Memo} {Lower : Place → Place → Prop}

mutual
theorem Placed.mono (h : ∀ π o, M π = some o → G π = some o)
    {π : Place} (hp : Placed c M π) : Placed c G π :=
  match π, hp with
  | _, .root hr => .root hr
  | _, .read hπ hr => .read (Placed.mono h hπ) (hr.mono h)
  | _, .list hπ hv ht he => .list (Placed.mono h hπ) (h _ _ hv) ht he
  | _, .inst hv hj hd hm => .inst (PlacedValue.mono h hv) hj hd hm
  | _, .size hv hj hd ht hr => .size (PlacedValue.mono h hv) hj hd ht hr

theorem PlacedValue.mono (h : ∀ π o, M π = some o → G π = some o)
    {v : Value} (hv : PlacedValue c M v) : PlacedValue c G v :=
  match v, hv with
  | _, .place hp ho => .place (Placed.mono h hp) (h _ _ ho)
  | _, .ready hp ht hr => .ready (PlacedValue.mono h hp) ht hr
  | _, .row hp hr => .row (PlacedValue.mono h hp) hr
end

private theorem finite_cover (h : WeakAssignment c Lower G) {R : Place → Prop}
    (defined : ∀ π, R π → G π ≠ none) (fin : {π | R π}.Finite) :
    ∃ es, IsAnswer c es ∧ (∀ π, R π → HasEntry es π) ∧
      (∀ i e, es[i]? = some e → R e.place ∨ ReadLater es i) ∧
      (∀ π o, Memo.ofEntries es π = some o → G π = some o) ∧
      G.Agree (Memo.ofEntries es) := by
  classical
  have mem (π : Place) : π ∈ fin.toFinset.toList ↔ R π := by simp
  obtain ⟨es,hg,hc⟩ := h.cover_targets defined fin.toFinset.toList fun π => (mem π).mp
  have sub : ∀ π o, Memo.ofEntries es π = some o → G π = some o :=
    fun _ _ he => G_ofEntries hg.1.1 hg.2.2 he
  exact ⟨es,hg.1,fun π hp => hc π ((mem π).mpr hp),hg.2.1,sub,
    fun π a b ha hb => Option.some.inj (ha.symm.trans (sub π b hb))⟩

theorem WeakAssignment.sweep (h : WeakAssignment c Lower G) (fin : {π | Swept c G π}.Finite) :
    ∃ es, SweepLaw c es := by
  obtain ⟨es,ok,hc,required,sub,ha⟩ := finite_cover h h.swept fin
  exact ⟨es,ok,fun π hp => hc π (hp.mono sub),fun i e he =>
    (required i e he).imp_left (SweepLaw.transport ha ok (fun π hp _ => hc π hp))⟩

theorem WeakAssignment.total (h : WeakAssignment c Lower G)
    (defined : ∀ π, Placed c G π → G π ≠ none) (fin : {π | Placed c G π}.Finite) :
    ∃ es, TotalLaw c es := by
  obtain ⟨es,ok,hc,required,sub,ha⟩ := finite_cover h defined fin
  have covers : ∀ π, Placed c (Memo.ofEntries es) π → HasEntry es π :=
    fun π hp => hc π (hp.mono sub)
  have coversIn : ∀ π, PlacedIn c es π → HasEntry es π := fun π hp => covers π hp.placed
  refine ⟨es,ok,covers,placed_all ok (fun i e he => (required i e he).imp_left ?_)⟩
  intro hp
  exact (TotalLaw.transport ha ok (fun π _ => covers π) hp).placedIn coversIn

theorem WeakAssignment.finite_swept {A : Annotations} (h : WeakAssignment c Lower G)
    (shape : Shaped c.prog A) (scope : Scoped c.prog A) (ann : c.ann = A)
    (intake : c.Intake) : {π | Swept c G π}.Finite := by
  obtain ⟨es,agree,ok,cover,-⟩ := h.sweep_of_structure shape scope ann intake
  refine (es.map (·.place)).finite_toSet.subset ?_
  intro π hp
  exact List.mem_map.mpr (cover π (SweepLaw.transport agree ok (fun π _ => cover π) hp))

theorem WeakAssignment.finite_placed {A : Annotations} (h : WeakAssignment c Lower G)
    (shape : Shaped c.prog A) (scope : Scoped c.prog A) (ann : c.ann = A)
    (intake : c.Intake)
    (defined : ∀ es, GoodAnsR c (PlacedIn c) G es → ∀ π, PlacedIn c es π → G π ≠ none) :
    {π | Placed c G π}.Finite := by
  obtain ⟨es,agree,ok,cover,-⟩ := h.total_of_structure shape scope ann intake defined
  refine (es.map (·.place)).finite_toSet.subset ?_
  intro π hp
  exact List.mem_map.mpr (cover π (TotalLaw.transport agree ok (fun π _ => cover π) hp))

end Lemma.Ir
