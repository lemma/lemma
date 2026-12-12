module
public import Proofs.QueryOutcomeFrameOwnOut

/-! Part OE of goal 5, run 27, step (1): **`FrameOwn.step_hold`**, the 54 rules of `Step` once, for the
check with owners (`QueryOutcomeFrameOwn`). As `FrameHold.step_hold`, with `own` asked of the owner
pairs of the members that a name, a projection and a keyed operation read (`hname`, `hproj`, `hkey`),
and the reads concluded for the places the outcome flows from (`Place.Flows`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameOwn

open ListKeysProof

variable {C : Check}

theorem mapM_inst_sit {os : List Outcome} {js : List Instance} (hos : ∀ x ∈ os, HoldO C x)
    (hj : os.mapM Outcome.inst? = some js) : ∀ j ∈ js, HoldI C j := by
  intro j hj'
  obtain ⟨x, hx, hxj⟩ := FRFoldKeyed.mapM_mem hj j hj'
  cases x with
  | val v =>
    cases v <;> simp [Outcome.inst?] at hxj
    subst hxj
    exact (hos _ hx).inst_inv
  | violation _ _ => simp [Outcome.inst?] at hxj

theorem HoldI.holds {i : Instance} (h : HoldI C i) : C.inst i := by
  cases h with
  | mk hs _ => exact hs


/-- **The rule of a place in a frame that satisfies `C`**, read in a memo that keeps `C`, gives an
outcome that satisfies `C`, and the places it reads that its outcome flows from (`Place.Flows`) are in
frames that satisfy `C`, when `C.inst` holds at the instance that an application or a row of the place
makes, `C.bind` holds of the elements of every list that the place reads in its own frame, and `C.own`
holds of the owner pairs of the members that a name, a projection or a keyed operation reads. -/
theorem step_hold {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (happ : ∀ f n args, π.expr = .apply f n args →
      o = Outcome.val (.inst (.mk f (π.frame.instance.path ++ [.application n] ++
        π.frame.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame)))) →
      C.inst (.mk f (π.frame.instance.path ++ [.application n] ++
        π.frame.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame))))
    (hrow : ∀ l fb D m dd n, π.expr = .given l fb →
      c.prog.definitions[π.frame.instance.definition]? = some D →
      D.member l = some m → (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
      π.frame.instance.argument l = none →
      c.req (π.frame.instance.path ++ [.label l]) = some (.rows n) →
      ∀ j < n, C.inst (.mk dd (π.frame.instance.path ++ [.label l, .position (j + 1)]) []))
    (hbind : ∀ l b v ts, π.expr.bodyOp? = some (l, b) → M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        C.bind π.frame π.expr t (j + 1))
    (hname : ∀ l, π.expr = .name l → C.own π.frame.instance (some l))
    (hproj : ∀ e l ds ty j, π.expr = .project e l ds ty → M ⟨π.frame, e⟩ = some (.val (.inst j)) →
      C.own j (some l))
    (hkey : ∀ l v ts, (π.expr = .unique l ∨ π.expr = .index l) → M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ t ∈ ts, ∀ rt j, Forces M t rt (.val (.inst j)) → HoldI C j →
        ∀ D, c.prog.definitions[j.definition]? = some D → ∀ k ∈ D.key, C.own j (some k))
    (hM : SoundHold C M)
    (hF : HoldF C π.frame) (h : Step c M π rs o) :
    HoldO C o ∧ ∀ r ∈ rs, π.Flows r → HoldF C r.frame := by
  have full : ∀ {o : Outcome} {rs : List Place}, HoldO C o ∧ (∀ r ∈ rs, HoldF C r.frame) →
      HoldO C o ∧ ∀ r ∈ rs, π.Flows r → HoldF C r.frame :=
    fun ⟨h1, h2⟩ => ⟨h1, fun r hr _ => h2 r hr⟩
  obtain ⟨Φ, e⟩ := π
  change HoldF C Φ at hF
  cases h with
  | boolean => exact full ⟨HoldV.bool _, by simp⟩
  | number => exact full ⟨HoldV.num _, by simp⟩
  | text => exact full ⟨HoldV.text _, by simp⟩
  | self => exact full ⟨HoldV.inst hF.instance', by simp⟩
  | «name» hD hm h =>
    exact full ⟨hM _ _ h (hF.instance'.frame (hname _ rfl)), by simpa using hF.instance'.frame (hname _ rfl)⟩
  | binder ht h => exact full (forces_sit hM h (hF.binder ht))
  | project he hD hm h =>
    have hj := (hM _ _ he hF).inst_inv
    have hjF := hj.frame (hproj _ _ _ _ _ rfl he)
    refine full ⟨hM _ _ h hjF, ?_⟩
    simp [hF, hjF]
  | projectNone he hn => exact full ⟨HoldO.noValue hn, by simpa using hF⟩
  | @apply _ f n args =>
    refine full ⟨HoldV.inst (HoldI.mk (happ f n args rfl rfl) ?_), by simp⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact HoldT.pending hF
  | givenBound hb h => exact full (forces_sit hM h (hF.instance'.argument hb))
  | givenSupplied hb hD hm hr h =>
    exact ⟨readsSup_sit (fun dd hT n hn j hj => hrow _ _ _ _ dd n rfl hD hm hT hb (hn ▸ hr) j hj) h,
      fun r _ hf => by simp [Place.Flows, hb] at hf⟩
  | givenFallback hb hr h => exact full ⟨hM _ _ h hF, by simpa using hF⟩
  | givenPresent hb hr => exact full ⟨HoldO.raise _ _ _, by simp⟩
  | unit h hs ho =>
    exact ⟨strict_triv ho (fun vs hf => unitOut_sit hf), fun r _ hf => by simp [Place.Flows] at hf⟩
  | sizeOf hΦ hD he hh ho => exact full ⟨sizeOut_sit ho (hM _ _ hh hF), by simpa using hF⟩
  | prim h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (places_sit hF _))
      (fun vs _ hf => primOut_sit hf), places_sit hF _⟩
  | range h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => rangeOut_sit hvs hf), by simp [hF]⟩
  | lower h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => endOut_sit hvs hf), by simp [hF]⟩
  | upper h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => endOut_sit hvs hf), by simp [hF]⟩
  | member h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => memberOut_sit hf), by simp [hF]⟩
  | and h ho =>
    exact full ⟨junction_sit ho, (getJunction_sit hM h (places_sit hF _)).1⟩
  | or h ho =>
    exact full ⟨junction_sit ho, (getJunction_sit hM h (places_sit hF _)).1⟩
  | choose h => exact full (chooses_sit hM h hF)
  | violate h ho =>
    refine full ⟨strict_sit ho (gets_sit hM h (places_sit hF _)) ?_, places_sit hF _⟩
    intro vs _ hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact HoldO.raise _ _ _
  | list =>
    refine full ⟨HoldV.list ?_, by simp⟩
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact HoldT.pending hF
  | append h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => appendOut_sit hvs hf), by simp [hF]⟩
  | map hl hva =>
    have hts := (hM _ _ hl hF).asList_inv hva
    refine full ⟨HoldV.list ?_, by simp [hF]⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact HoldT.pending (hF.extend (hts _ (List.getElem_mem hi))
      (hbind _ _ _ _ rfl hl hva i _ (List.getElem?_eq_getElem hi)))
  | mapNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | filter hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine full ⟨strict_sit ho (gets_sit hM h (hep _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (keep_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ r hr
  | filterNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | sort hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine full ⟨strict_sit ho (gets_sit hM h (hep _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact HoldV.list (fun t ht => hts t (sortThunks_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ r hr
  | sortNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | find hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := finds_hold hM h hF hts (fun i t ht => by
      rw [Nat.add_comm]; exact hbind _ _ _ _ rfl hl hva i t ht)
    refine full ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | findNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | any hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva) _)
    refine full ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | anyNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | all hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_sit hM h (elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva) _)
    refine full ⟨junction_sit ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | allNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | sum hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine full ⟨strict_sit ho (gets_sit hM h (hep _)) (fun vs _ hf => sumOut_sit hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ r hr
  | sumNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | product hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := elementPlaces_hold hF hts (hbind _ _ _ _ rfl hl hva)
    refine full ⟨strict_sit ho (gets_sit hM h (hep _))
      (fun vs hvs hf => productOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ r hr
  | productNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | top h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (by simp [hF]))
      (fun vs hvs hf => topOut_sit hvs hf), by simp [hF]⟩
  | first hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (by simp))
    refine full ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | firstEmpty hl _ => exact full ⟨HoldO.raise _ _ _, by simp [hF]⟩
  | firstNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | last hl hva ht h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_sit hM h (hts _ (List.mem_of_getLast? ht))
    refine full ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | lastEmpty hl _ => exact full ⟨HoldO.raise _ _ _, by simp [hF]⟩
  | lastNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | unique hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h (hkey _ _ _ (Or.inl rfl) hl hva) hts
    refine full ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | uniqueNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | index hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_sit hM h (hkey _ _ _ (Or.inr rfl) hl hva) hts
    refine full ⟨strict_sit ho h2 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | indexNone hl hn => exact full ⟨HoldO.noValue hn, by simp [hF]⟩
  | lookup h ho =>
    exact full ⟨strict_sit ho (gets_sit hM h (places_sit hF (_ :: _)))
      (fun vs hvs hf => lookupOut_sit hvs hf), places_sit hF (_ :: _)⟩



end FrameOwn

end Lemma.Ir
