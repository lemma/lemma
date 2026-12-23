module
public import Proofs.QueryRankWorldPath

/-! The `given` and path group (prefix `RKP`): what a supplied value reads, in the rule of a
`given` (`Step.givenSupplied`, `ReadsSup`). The instance at a path that the request makes, at a site,
is good, of the definition of the site, and bound by arguments only where its application seals
them; the places read to find it are good leaves; and the sizes of the units read are good and of
the rank of the unit, below the member (`Shape.amount`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

theorem RKP.memo_sub {M : Memo} {rs rs' : List Place} (h : RKMemo w A M rs)
    (hs : ∀ x ∈ rs', x ∈ rs) : RKMemo w A M rs' :=
  fun r hr o' hM => h r (hs r hr) o' hM

theorem RKP.memo_ok (H : TS.Hyp w A) {M : Memo} {rs : List Place} (h : RKMemo w A M rs) :
    ∀ r ∈ rs, ∀ o', M r = some o' → TS.OutOK w A r o' :=
  fun r hr o' hM => TS.mayOut_ok H (h r hr o' hM).1

/-- The instance at a path that the request makes, at a site, in the rule of a `given`. -/
theorem RKP.instanceAt_good (H : TS.Hyp w A) {M : Memo} {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt w.ctx M q i rs) :
    RKMemo w A M rs → w.ctx.PathMade q → ∀ d, w.ctx.evidence.site q = some d →
      GoodI w A i ∧ i.definition = d ∧
        (∀ l t, i.argument l = some t → w.ctx.evidence.Sealed q l) ∧
        ∀ r ∈ rs, GoodP w A r ∧ LeafW w r := by
  induction h with
  | root hq =>
    intro _ _ d hs
    subst hq
    refine ⟨GoodI.mk (by simp [Key.rows, Key.rowsRev]) (by simp) (Ren.ms_root w.ctx) (by simp), ?_, ?_, by simp⟩
    · exact (FramesSitedProof.site_nil (Ctx.sitesRight w.ctx) hs).symm
    · intro l t ht
      simp [Instance.argument, Instance.arguments] at ht
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro hM hmade d hs
    subst hq
    obtain ⟨d0, l', args, hs0, hap⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight w.ctx) hs
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.application n]) (by rw [e2]; simp)
    obtain ⟨hgi, hdi, -, hrs⟩ :=
      ih (RKP.memo_sub hM fun x hx => List.mem_append_left _ hx) hmade' d0 hs0
    have hap' := hap
    rw [← hdi, he] at hap'
    simp only [Option.some.injEq, Prod.mk.injEq] at hap'
    obtain ⟨rfl, rfl⟩ := hap'
    have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H (RKP.memo_sub hM fun x hx =>
      List.mem_append_left _ hx))).1
    obtain ⟨hgp, hleaf⟩ := RKP.app_good H hgi hiT he
    obtain ⟨hmo, hro⟩ := hM _ (List.mem_append_right _ (List.mem_singleton_self _)) _ hm
    have hgj : GoodI w A j := by
      have hv := hro hgp (.inst j) rfl
      cases hv with
      | inst h0 => exact h0
    have hj := Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hmo
    refine ⟨hgj, by rw [hj]; rfl, ?_, ?_⟩
    · intro l2 t ht
      have hmem := RKP.argument_mem ht
      rw [hj] at hmem
      simp only [Instance.arguments, List.mem_map] at hmem
      obtain ⟨a, ha, hae⟩ := hmem
      simp only [Prod.mk.injEq] at hae
      exact Or.inl ⟨p, d0, n, d, args, rfl, hs0, ⟨l, hap⟩, List.mem_map.mpr ⟨a, ha, hae.1⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hrs r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨hgp, hleaf⟩
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro hM hmade d hs
    subst hq
    obtain ⟨d0, D', m', hs0, hD', hm', hg, hty⟩ := Site.inv_row ((Ctx.sitesRight w.ctx _ _).mp hs)
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.label l, .position (k + 1)]) (by rw [e2]; simp)
    have hMi : RKMemo w A M rs :=
      RKP.memo_sub hM fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
    obtain ⟨hgi, hdi, hseal, hrs⟩ :=
      ih hMi hmade' d0 ((Ctx.sitesRight w.ctx _ _).mpr hs0)
    rw [← hdi, hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
    have hip : i.path = p := InstanceAt.path_eq hi
    have harg : i.argument l = none := by
      obtain ⟨p', l', d'', D'', m'', hk, -, -, -, -, -, hns⟩ :=
        H.setup.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
      obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
      subst hl'
      cases ha : i.argument l with
      | none => rfl
      | some t' => exact (hns (hseal _ t' ha)).elim
    obtain ⟨fb, hfb⟩ := RKP.member_given H hD hmm hg
    have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hMi)).1
    have hgm := (member_good H hgi hiT hD hmm).1
    have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
      refine Or.inl ⟨n, ?_⟩
      show w.ctx.req (i.path ++ [.label l]) = _
      rw [hip]
      exact hn
    have hleaf : LeafW w ⟨i.frame l, m.expr⟩ := Or.inr ⟨l, fb, D, m, d, hfb, harg, hD, hmm, hty, hrq⟩
    obtain ⟨hmo, hro⟩ := hM _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))) _ hm
    have hel : ElemFrom w ⟨i.frame l, m.expr⟩ t :=
      ElemFrom.list hmo (rfl : (Value.list ts).asList? = some ts) (List.mem_of_getElem? ht)
    rw [hfb] at hel
    obtain ⟨x, rfl, hx⟩ := RKP.given_elem (Φ := i.frame l) hD hmm harg hrq hty hel
    cases hf
    obtain ⟨har, hdr⟩ := hx r rfl
    have hgr : GoodI w A r := by
      have hv := hro hgm (.list ts) rfl
      cases hv with
      | list hts =>
        have ht0 := hts _ (List.mem_of_getElem? ht)
        cases ht0 with
        | ready hv0 =>
          cases hv0 with
          | inst h0 => exact h0
    refine ⟨hgr, hdr, ?_, ?_⟩
    · intro l2 t2 ht2
      have site : w.ctx.evidence.site i.path = some i.definition := by
        rw [hip, hdi]
        exact (Ctx.sitesRight _ _ _).mpr hs0
      rw [← hp]
      rcases har with ⟨j, hj⟩ | hj
      · rw [hj] at ht2 ⊢
        obtain ⟨_, _, mem, _, _⟩ := RecursiveRows.row_argument_inv hD hmm ht2
        exact RecursiveRows.row_sealed hD hmm site mem
      · rw [hj] at ht2
        simp [Instance.argument, Instance.arguments] at ht2
    · intro x hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · rcases List.mem_append.mp hx' with hx' | hx'
        · exact hrs x hx'
        · simp only [List.mem_singleton] at hx'
          subst hx'
          exact ⟨hgm, hleaf⟩
      · cases hx'

/-- What a path that an amount names reads, and the instance it gives. -/
theorem RKP.pathRead_good (H : TS.Hyp w A) {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead w.ctx M q o rs) (hM : RKMemo w A M rs) {dd : Nat}
    (hs : w.ctx.evidence.site q = some dd) :
    (∀ r ∈ rs, GoodP w A r ∧ LeafW w r) ∧
      ∀ j, o = .val (.inst j) → GoodI w A j ∧ InstTyW w.ctx.prog A j ∧ j.definition = dd := by
  cases h with
  | inst hi hm =>
    obtain ⟨hgi, hdi, -, hrs⟩ := RKP.instanceAt_good H hi hM hm dd hs
    refine ⟨hrs, fun j hj => ?_⟩
    simp only [Outcome.val.injEq, Value.inst.injEq] at hj
    subst hj
    exact ⟨hgi, (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hM)).1, hdi⟩
  | @missing p i rest l j D m rs hi hmp hD hmm hg hb hreq hq hM' =>
    obtain ⟨d0, d', D', m', hs0, hD', hm', -, hty⟩ := RKP.site_row hq hs
    have hMi : RKMemo w A M rs := RKP.memo_sub hM fun x hx => List.mem_append_left _ hx
    obtain ⟨hgi, hdi, -, hrs⟩ := RKP.instanceAt_good H hi hMi hmp d0 hs0
    rw [← hdi, hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hMi)).1
    refine ⟨fun r hr => ?_, fun j hj => by simp [Ctx.raise] at hj⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hrs r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨(member_good H hgi hiT hD hmm).1,
        Or.inr ⟨l, none, D, m, d', hg, hb, hD, hmm, hty, Or.inr rfl⟩⟩

/-- What the paths that an amount names read, and the instances they give. -/
theorem RKP.pathsReadW_good (H : TS.Hyp w A) {M : Memo} {wo : Outcome} {ks : List Key}
    {os : List Outcome} {rj : List Place} (h : PathsReadW w.ctx M wo ks os rj) :
    RKMemo w A M rj → (∀ q ∈ ks, ∃ dd, w.ctx.evidence.site q = some dd) → (∀ v, wo ≠ .val v) →
      (∀ r ∈ rj, GoodP w A r ∧ LeafW w r) ∧
      ∀ (k : Nat) (j : Instance), os[k]? = some (.val (.inst j)) →
        ∃ q dd, ks[k]? = some q ∧ w.ctx.evidence.site q = some dd ∧ GoodI w A j ∧
          InstTyW w.ctx.prog A j ∧ j.definition = dd := by
  induction h with
  | nil => intro _ _ _; exact ⟨fun r hr => by simp at hr, fun k j hk => by simp at hk⟩
  | @read q rest o os r rr hok hp hr ih =>
    intro hM hks hw
    obtain ⟨dd, hs⟩ := hks q List.mem_cons_self
    obtain ⟨hr1, hr2⟩ := RKP.pathRead_good H hp
      (RKP.memo_sub hM fun x hx => List.mem_append_left _ hx) hs
    obtain ⟨ih1, ih2⟩ := ih (RKP.memo_sub hM fun x hx => List.mem_append_right _ hx)
      (fun q' hq' => hks q' (List.mem_cons_of_mem _ hq')) hw
    refine ⟨fun x hx => ?_, fun k j hk => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hr1 x hx
      · exact ih1 x hx
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact ⟨q, dd, rfl, hs, hr2 j hk⟩
      | succ k =>
        obtain ⟨q', dd', hq', hs', hj⟩ := ih2 k j (by simpa using hk)
        exact ⟨q', dd', by simpa using hq', hs', hj⟩
  | @wrong q rest os rr hwr hr ih =>
    intro hM hks hw
    obtain ⟨ih1, ih2⟩ := ih hM (fun q' hq' => hks q' (List.mem_cons_of_mem _ hq')) hw
    refine ⟨ih1, fun k j hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact (hw _ hk).elim
    | succ k =>
      obtain ⟨q', dd', hq', hs', hj⟩ := ih2 k j (by simpa using hk)
      exact ⟨q', dd', by simpa using hq', hs', hj⟩

/-- What a place reads to read a supplied value, for a request of the world. -/
def RKP.SupRead (w : World) (A : Annotations) (d l : Nat) (r : Place) : Prop :=
  GoodP w A r ∧ (LeafW w r ∨ ∃ (j : Instance) (m u : Nat), r = ⟨j.sizeFrame, .sizeOf m u⟩ ∧
    A.unitRank j.definition m u < (A.member d l).rank)

mutual

theorem RKP.readsSup_good (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rr o) (hM : RKMemo w A M rr) :
    ∀ r ∈ rr, RKP.SupRead w A i.definition l r := by
  cases h with
  | wrong _ => intro r hr; simp at hr
  | bool => intro r hr; simp at hr
  | num _ => intro r hr; simp at hr
  | text _ => intro r hr; simp at hr
  | @amount M' n fs os osS rj o hs hj hgt ho =>
    have hu : ∀ f ∈ fs, ∃ dd e, w.ctx.evidence.site f.1 = some dd ∧
        (w.ctx.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
        w.ctx.evidence.unit dd f.2.1 f.2.2.1 < w.ctx.evidence.member i.definition l := by
      cases hs with
      | amount _ _ hu _ => exact hu
    obtain ⟨hp1, hp2⟩ := RKP.pathsReadW_good H hj
      (RKP.memo_sub hM fun x hx => List.mem_append_left _ hx)
      (fun q hq => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        obtain ⟨dd, -, hs', -⟩ := hu f hf
        exact ⟨dd, hs'⟩)
      (fun v hv => by simp [Ctx.raise] at hv)
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨(hp1 r hr).1, Or.inl (hp1 r hr).2⟩
    · obtain ⟨k, nm, j, hnm, hos, rfl⟩ := QuerySimGiven.sizePlaces_mem hr
      rw [List.getElem?_map] at hnm
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hnm
      obtain ⟨q, dd, hq, hsq, hgj, hjT, hjd⟩ := hp2 k j hos
      rw [List.getElem?_map, hf] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      obtain ⟨dd', e, hs', he, hlt⟩ := hu f (List.mem_of_getElem? hf)
      rw [hsq] at hs'
      cases hs'
      obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
      rw [← hjd] at hD
      have hag := H.setup.agrees
      rw [hag.1, hag.2.1] at hlt
      refine ⟨(RKP.size_good hgj hjT hD hsz).1, Or.inr ⟨j, f.2.1, f.2.2.1, rfl, ?_⟩⟩
      rw [hjd]
      exact hlt
  | ratio _ _ => intro r hr; simp at hr
  | range _ ha hb _ =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact RKP.readsSup_good H ha (RKP.memo_sub hM fun x hx => List.mem_append_left _ hx) r hr
    · exact RKP.readsSup_good H hb (RKP.memo_sub hM fun x hx => List.mem_append_right _ hx) r hr
  | list _ hi _ => exact RKP.readsItems_good H hi hM
  | rowsInst _ => intro r hr; simp at hr
  | rowsRow => intro r hr; simp at hr

theorem RKP.readsItems_good (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm e xs rs os) (hM : RKMemo w A M rs) :
    ∀ r ∈ rs, RKP.SupRead w A i.definition l r := by
  cases h with
  | nil => intro r hr; simp at hr
  | cons hx hrd =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact RKP.readsSup_good H hx (RKP.memo_sub hM fun x hx' => List.mem_append_left _ hx') r hr
    · exact RKP.readsItems_good H hrd (RKP.memo_sub hM fun x hx' => List.mem_append_right _ hx')
        r hr

end

end Rank

end QueryDepthW

end Lemma.Ir
