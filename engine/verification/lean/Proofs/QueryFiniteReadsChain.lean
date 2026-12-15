module
public import Proofs.QueryFiniteReadsList
public import Proofs.QueryRankWorldPathInv

/-! Part Fin (b) of the finite world, the paths of a supplied value: the instance at a path that the
rule of a `given` finds (`InstanceAt`), with what it reads, is one of finitely many for each path,
by induction on its length; so a supplied value, which names finitely many units, reads finitely many
places (`ReadsSup`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## The units a supplied value names -/

theorem finB_names_finite : ∀ rv : ReqVal, {f | rv.Names f}.Finite
  | .amount _ fs => (List.finite_toSet fs).subset fun f hf => by
      cases hf with
      | amount h => exact h
  | .range a b => ((finB_names_finite a).union (finB_names_finite b)).subset fun f hf => by
      cases hf with
      | rangeLo h => exact Or.inl h
      | rangeHi h => exact Or.inr h
  | .list items => (Set.Finite.biUnion (List.finite_toSet items) fun x hx =>
      finB_names_finite x).subset fun f hf => by
      cases hf with
      | item hx h => exact Set.mem_biUnion hx h
  | .bool _ => Set.finite_empty.subset fun f hf => by cases hf
  | .num _ => Set.finite_empty.subset fun f hf => by cases hf
  | .text _ => Set.finite_empty.subset fun f hf => by cases hf
  | .ratio _ _ => Set.finite_empty.subset fun f hf => by cases hf
  | .rows _ => Set.finite_empty.subset fun f hf => by cases hf
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)

/-! ## Members and applications of an instance -/

/-- The places of the members of an instance. -/
def finBMembers (P : Program) (j : Instance) : Set Place :=
  {ρ | ∃ D l m, P.definitions[j.definition]? = some D ∧ D.member l = some m ∧
    ρ = ⟨j.frame l, m.expr⟩}

theorem finB_members_finite (P : Program) (j : Instance) : (finBMembers P j).Finite := by
  refine (Set.Finite.biUnion (fin_option P.definitions[j.definition]? id) fun D _ =>
    List.finite_toSet (D.members.map fun m => (⟨j.frame m.label, m.expr⟩ : Place))).subset ?_
  rintro ρ ⟨D, l, m, hD, hm, rfl⟩
  refine Set.mem_biUnion ⟨D, hD, rfl⟩ ?_
  have hmem := List.mem_of_find?_eq_some hm
  have hl : m.label = l := by simpa using List.find?_some hm
  subst hl
  exact List.mem_map_of_mem (f := fun m : MemberDecl => (⟨j.frame m.label, m.expr⟩ : Place)) hmem

/-- The places of the applications named in a key, in an instance. -/
def finBApps (ev : Evidence) (q : Key) (i : Instance) : Set Place :=
  {ρ | ∃ n l e, Segment.application n ∈ q ∧ ev.application i.definition n = some (l, e) ∧
    ρ = ⟨i.frameOf l, e⟩}

theorem finB_apps_finite (ev : Evidence) (q : Key) (i : Instance) : (finBApps ev q i).Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet q) fun s _ =>
    (show {ρ : Place | ∃ n l e, s = .application n ∧ ev.application i.definition n = some (l, e) ∧
        ρ = ⟨i.frameOf l, e⟩}.Finite from finB_sub ?_)).subset ?_
  · rintro x ⟨n, l, e, rfl, he, rfl⟩ y ⟨n', l', e', hn, he', rfl⟩
    cases hn
    rw [he] at he'
    cases he'
    rfl
  · rintro ρ ⟨n, l, e, hn, he, rfl⟩
    exact Set.mem_biUnion hn ⟨n, l, e, rfl, he, rfl⟩

/-! ## Instances at paths -/

/-- The instances at the path `q` that a rule below `π` may find, with what it reads. -/
def finBChainC (w : World) (A : Annotations) (π : Place) (q : Key) : Set (Instance × List Place) :=
  {x | ∃ M, InstanceAt w.ctx M q x.1 x.2 ∧ (∀ r ∈ x.2, ∀ o', M r = some o' → MayOut w r o') ∧
    ∀ r ∈ x.2, finBLow w A π r}

theorem finB_chainC_sub {π : Place} {q : Key} {i : Instance} {rs rs' : List Place} {M : Memo}
    (h : InstanceAt w.ctx M q i rs)
    (hr : ∀ r ∈ rs', ∀ o', M r = some o' → MayOut w r o') (hlow : ∀ r ∈ rs', finBLow w A π r)
    (hsub : ∀ r ∈ rs, r ∈ rs') : (i, rs) ∈ finBChainC w A π q :=
  ⟨M, h, fun r h' => hr r (hsub r h'), fun r h' => hlow r (hsub r h')⟩

theorem finB_chainC_finite (hR : RankedWorld w A) {π : Place} (hIH : finIH w A π) :
    ∀ n (q : Key), q.length = n → (finBChainC w A π q).Finite := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqn
    by_cases hq0 : q = []
    · subst hq0
      refine (Set.finite_singleton ((.mk w.ctx.prog.root [] [] : Instance), ([] : List Place))).subset
        ?_
      rintro ⟨i, rs⟩ ⟨M, h, -, -⟩
      cases h with
      | root => rfl
      | app _ _ _ _ hq => simp at hq
      | row _ _ _ _ _ _ _ hq => simp at hq
    · have hn : 0 < n := by
        subst hqn
        exact List.length_pos_iff.mpr hq0
      have h1 := ih (n - 1) (by omega) q.dropLast (by simp [hqn])
      have h2 := ih (n - 1 - 1) (by omega) q.dropLast.dropLast (by simp [hqn])
      refine ((Set.Finite.biUnion h1 fun x _ => Set.Finite.biUnion
          (finB_apps_finite w.ctx.evidence q x.1) fun P _ =>
            (finB_insts_finite (q := P) hIH).prod (Set.finite_singleton (x.2 ++ [P]))).union
        (Set.Finite.biUnion h2 fun x _ => Set.Finite.biUnion
          (finB_members_finite w.ctx.prog x.1) fun P _ => Set.Finite.biUnion
            (finB_elems_finite (q := P) hIH) fun t ht =>
              (finB_thunkInsts_finite hR hIH ht).prod
                (Set.finite_singleton (x.2 ++ [P] ++ t.reads)))).subset ?_
      rintro ⟨i, rs⟩ ⟨M, h, hr, hlow⟩
      cases h with
      | root hq => exact absurd hq hq0
      | @app q' p i0 j n0 l e rs0 hi he hm hp hq =>
        subst hq
        have hP : (⟨i0.frameOf l, e⟩ : Place) ∈ rs0 ++ [⟨i0.frameOf l, e⟩] :=
          List.mem_append_right _ List.mem_cons_self
        refine Or.inl (Set.mem_biUnion (x := (i0, rs0)) ?_ (Set.mem_biUnion
          (x := ⟨i0.frameOf l, e⟩) ⟨n0, l, e, by simp, he, rfl⟩ ⟨⟨hlow _ hP, hr _ hP _ hm⟩, Set.mem_singleton_iff.mpr rfl⟩))
        rw [List.dropLast_concat]
        exact finB_chainC_sub hi hr hlow fun r h' => List.mem_append_left _ h'
      | @row q' p i0 r l k D m ts t rs0 rt hi hD hmm hm ht hF hp hq =>
        subst hq
        have hP : (⟨i0.frame l, m.expr⟩ : Place) ∈ rs0 ++ [⟨i0.frame l, m.expr⟩] ++ rt :=
          List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have hts : ts ∈ finBLists w A π ⟨i0.frame l, m.expr⟩ := ⟨hlow _ hP, _, hr _ hP _ hm, rfl⟩
        have hFo := finB_forceOut hF fun r' h' => hr r' (List.mem_append_right _ h')
        rw [finB_forces_reads hF] at hr hlow ⊢
        refine Or.inr (Set.mem_biUnion (x := (i0, rs0)) ?_ (Set.mem_biUnion
          (x := ⟨i0.frame l, m.expr⟩) ⟨D, l, m, hD, hmm, rfl⟩ (Set.mem_biUnion (x := t)
            ⟨ts, hts, List.mem_of_getElem? ht⟩ ⟨hFo, Set.mem_singleton_iff.mpr rfl⟩)))
        have : (p ++ [Segment.label l, Segment.position (k + 1)]).dropLast.dropLast = p := by
          simp [List.dropLast_append_of_ne_nil]
        rw [this]
        exact finB_chainC_sub hi hr hlow fun r' h' =>
          List.mem_append_left _ (List.mem_append_left _ h')

/-! ## Paths and supplied values -/

/-- What reading the path `q` may read: what finding the instance at a prefix of it reads, and the
members of that instance. -/
def finBPathCover (w : World) (A : Annotations) (π : Place) (q : Key) : Set Place :=
  ⋃ p ∈ {p | p ∈ q.inits}, ⋃ x ∈ finBChainC w A π p, ({ρ | ρ ∈ x.2} ∪ finBMembers w.ctx.prog x.1)

/-- The size of a unit in an instance at its path. -/
def finBSizeCover (w : World) (A : Annotations) (π : Place) (f : Key × Nat × Nat × Int) :
    Set Place :=
  ⋃ x ∈ finBChainC w A π f.1, {(⟨x.1.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ : Place)}

/-- What reading a supplied value may read. -/
def finBSupCover (w : World) (A : Annotations) (π : Place) (rv : ReqVal) : Set Place :=
  ⋃ f ∈ {f | rv.Names f}, (finBPathCover w A π f.1 ∪ finBSizeCover w A π f)

theorem finB_supCover_finite (hR : RankedWorld w A) {π : Place} (hIH : finIH w A π)
    (rv : ReqVal) : (finBSupCover w A π rv).Finite := by
  refine Set.Finite.biUnion (finB_names_finite rv) fun f _ => ?_
  refine Set.Finite.union ?_ ?_
  · exact Set.Finite.biUnion (List.finite_toSet f.1.inits) fun p _ =>
      Set.Finite.biUnion (finB_chainC_finite hR hIH _ p rfl) fun x _ =>
        (List.finite_toSet x.2).union (finB_members_finite _ x.1)
  · exact Set.Finite.biUnion (finB_chainC_finite hR hIH _ f.1 rfl) fun x _ =>
      Set.finite_singleton _

theorem finB_pathRead_mem {π : Place} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead w.ctx M q o rs) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hlow : ∀ r ∈ rs, finBLow w A π r) :
    (∀ ρ ∈ rs, ρ ∈ finBPathCover w A π q) ∧
      ∀ j, o = .val (.inst j) → (j, rs) ∈ finBChainC w A π q := by
  cases h with
  | inst hi _ =>
    have hc := finB_chainC_sub hi hr hlow fun r h' => h'
    refine ⟨fun ρ hρ => Set.mem_biUnion (x := q) ((List.mem_inits _ _).mpr (List.prefix_refl q))
      (Set.mem_biUnion hc (Or.inl hρ)), ?_⟩
    intro j hj
    simp only [Outcome.val.injEq, Value.inst.injEq] at hj
    subst hj
    exact hc
  | @missing p i rest l j D m rs0 hi _ hD hmm _ _ _ hq _ =>
    have hc := finB_chainC_sub hi hr hlow fun r h' => List.mem_append_left _ h'
    have hpre : p ∈ q.inits := by
      rw [List.mem_inits, hq]
      exact ⟨[.label l, .position j] ++ rest, by simp⟩
    refine ⟨fun ρ hρ => ?_, fun j' hj => by simp [Ctx.raise] at hj⟩
    refine Set.mem_biUnion (x := p) hpre (Set.mem_biUnion hc ?_)
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact Or.inl hρ
    · simp only [List.mem_singleton] at hρ
      exact Or.inr ⟨D, l, m, hD, hmm, hρ⟩

theorem finB_pathsReadW_mem {π : Place} {M : Memo} {wo : Outcome} (hw : ∀ v, wo ≠ .val v) :
    ∀ {ks : List Key} {os : List Outcome} {rj : List Place}, PathsReadW w.ctx M wo ks os rj →
    (∀ r ∈ rj, ∀ o', M r = some o' → MayOut w r o') → (∀ r ∈ rj, finBLow w A π r) →
    (∀ ρ ∈ rj, ∃ q ∈ ks, ρ ∈ finBPathCover w A π q) ∧
      ∀ (k : Nat) (j : Instance), os[k]? = some (.val (.inst j)) →
        ∃ q rs, ks[k]? = some q ∧ (j, rs) ∈ finBChainC w A π q := by
  intro ks os rj h
  induction h with
  | nil => intro _ _; exact ⟨fun ρ hρ => by simp at hρ, fun k j hk => by simp at hk⟩
  | @read q rest o os r rr _ hp _ ih =>
    intro hr hlow
    obtain ⟨h1, h2⟩ := finB_pathRead_mem hp (fun x h' => hr x (List.mem_append_left _ h'))
      (fun x h' => hlow x (List.mem_append_left _ h'))
    obtain ⟨ih1, ih2⟩ := ih (fun x h' => hr x (List.mem_append_right _ h'))
      (fun x h' => hlow x (List.mem_append_right _ h'))
    refine ⟨fun ρ hρ => ?_, fun k j hk => ?_⟩
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨q, List.mem_cons_self, h1 ρ hρ⟩
      · obtain ⟨q', hq', h'⟩ := ih1 ρ hρ
        exact ⟨q', List.mem_cons_of_mem _ hq', h'⟩
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact ⟨q, r, rfl, h2 j hk⟩
      | succ k =>
        obtain ⟨q', rs', hq', hc⟩ := ih2 k j (by simpa using hk)
        exact ⟨q', rs', by simpa using hq', hc⟩
  | wrong _ _ ih =>
    intro hr hlow
    obtain ⟨ih1, ih2⟩ := ih hr hlow
    refine ⟨fun ρ hρ => ?_, fun k j hk => ?_⟩
    · obtain ⟨q', hq', h'⟩ := ih1 ρ hρ
      exact ⟨q', List.mem_cons_of_mem _ hq', h'⟩
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact (hw _ hk).elim
      | succ k =>
        obtain ⟨q', rs', hq', hc⟩ := ih2 k j (by simpa using hk)
        exact ⟨q', rs', by simpa using hq', hc⟩

mutual

theorem finB_readsSup_mem {π : Place} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rr o)
    (hr : ∀ r ∈ rr, ∀ o', M r = some o' → MayOut w r o') (hlow : ∀ r ∈ rr, finBLow w A π r) :
    ∀ ρ ∈ rr, ρ ∈ finBSupCover w A π rv := by
  cases h with
  | wrong _ => intro r hr; simp at hr
  | bool => intro r hr; simp at hr
  | num _ => intro r hr; simp at hr
  | text _ => intro r hr; simp at hr
  | @amount M' n fs os osS rj o _ hj _ _ =>
    obtain ⟨hp1, hp2⟩ := finB_pathsReadW_mem (fun v hv => by simp [Ctx.raise] at hv) hj
      (fun x h' => hr x (List.mem_append_left _ h'))
      (fun x h' => hlow x (List.mem_append_left _ h'))
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨q, hq, h'⟩ := hp1 ρ hρ
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact Set.mem_biUnion (x := f) (ReqVal.Names.amount hf) (Or.inl h')
    · obtain ⟨k, nm, j, hnm, hos, rfl⟩ := QuerySimGiven.sizePlaces_mem hρ
      rw [List.getElem?_map] at hnm
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hnm
      obtain ⟨q, rs, hq, hc⟩ := hp2 k j hos
      rw [List.getElem?_map, hf] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      exact Set.mem_biUnion (x := f) (ReqVal.Names.amount (List.mem_of_getElem? hf))
        (Or.inr (Set.mem_biUnion hc rfl))
  | ratio _ _ => intro r hr; simp at hr
  | range _ ha hb _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨f, hf, h'⟩ := Set.mem_iUnion₂.mp (finB_readsSup_mem ha
        (fun x h' => hr x (List.mem_append_left _ h'))
        (fun x h' => hlow x (List.mem_append_left _ h')) ρ hρ)
      exact Set.mem_biUnion (x := f) (ReqVal.Names.rangeLo hf) h'
    · obtain ⟨f, hf, h'⟩ := Set.mem_iUnion₂.mp (finB_readsSup_mem hb
        (fun x h' => hr x (List.mem_append_right _ h'))
        (fun x h' => hlow x (List.mem_append_right _ h')) ρ hρ)
      exact Set.mem_biUnion (x := f) (ReqVal.Names.rangeHi hf) h'
  | list _ hi _ => exact finB_readsItems_mem hi hr hlow
  | rowsInst _ => intro r hr; simp at hr
  | rowsRow => intro r hr; simp at hr

theorem finB_readsItems_mem {π : Place} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm e xs rs os)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hlow : ∀ r ∈ rs, finBLow w A π r) :
    ∀ ρ ∈ rs, ρ ∈ finBSupCover w A π (.list xs) := by
  cases h with
  | nil => intro r hr; simp at hr
  | cons hx hrd =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨f, hf, h'⟩ := Set.mem_iUnion₂.mp (finB_readsSup_mem hx
        (fun x h' => hr x (List.mem_append_left _ h'))
        (fun x h' => hlow x (List.mem_append_left _ h')) ρ hρ)
      exact Set.mem_biUnion (x := f) (ReqVal.Names.item List.mem_cons_self hf) h'
    · obtain ⟨f, hf, h'⟩ := Set.mem_iUnion₂.mp (finB_readsItems_mem hrd
        (fun x h' => hr x (List.mem_append_right _ h'))
        (fun x h' => hlow x (List.mem_append_right _ h')) ρ hρ)
      cases hf with
      | item hx' hf' =>
        exact Set.mem_biUnion (x := f) (ReqVal.Names.item (List.mem_cons_of_mem _ hx') hf') h'

end

end Rank

end QueryDepthW

end Lemma.Ir
