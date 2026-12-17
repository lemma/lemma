module
public import Proofs.QueryRenameStep2
public import Proofs.QueryDepth

/-! The premises of the world relations at places of the regions, renamed: the depth of a value,
the unknown element, `present` sources, values apart, rigid values, the flow of a read into a value,
`Supplied` and `World.Unsettled`. `WLaws` collects what the world must give: the laws of the
renaming (`Laws`), `Supplies` and `Changes` kept under renaming at places of the regions, and the
rows of a key of the regions kept. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

/-- What the world gives a renaming of the keys of two regions. -/
structure WLaws (w : World) (fk : Key → Key) (K : Key → Prop) : Prop where
  laws : Laws w.ctx fk K
  sup : ∀ Φ l, oF K Φ → w.Supplies Φ l → w.Supplies (rF fk Φ) l
  ch : ∀ π, oP K π → w.Changes π → w.Changes (rP fk π)
  rows : ∀ k, K k → Key.rows (fk k) = Key.rows k

/-! ## Depth -/

mutual

theorem thunk_depth {n : Nat} {t : Thunk} (h : Thunk.DepthLE n t) : Thunk.DepthLE n (rT fk t) :=
  match h with
  | .ready h => .ready (value_depth h)
  | .pending h => .pending (frame_depth h)

theorem value_depth {n : Nat} {v : Value} (h : Value.DepthLE n v) : Value.DepthLE n (rV fk v) :=
  match h with
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range ha hb => .range (value_depth ha) (value_depth hb)
  | .list h => by
    rw [rV_list]
    exact .list fun t ht => by
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      exact thunk_depth (h t0 ht0)
  | .inst h => .inst (inst_depth h)
  | .keyed hi hv => by
    rw [rV_keyed]
    refine .keyed (fun r hr => ?_) (fun r hr x hx => ?_)
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact inst_depth (hi r0 hr0)
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
      exact value_depth (hv r0 hr0 x0 hx0)

theorem inst_depth {n : Nat} {i : Instance} (h : Instance.DepthLE n i) :
    Instance.DepthLE n (rI fk i) :=
  match h with
  | .mk h => by
    rw [rI_mk]
    exact .mk fun a ha => by
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      exact thunk_depth (h a0 ha0)

theorem frame_depth {n : Nat} {Φ : Frame} (h : Frame.DepthLE n Φ) : Frame.DepthLE n (rF fk Φ) :=
  match h with
  | @Frame.DepthLE.mk _ i bs ow hi hb => by
    show Frame.DepthLE n (.mk (rI fk i) (rBs fk bs) ow)
    rw [rBs_eq]
    exact .mk (inst_depth hi) fun b hb' hne => by
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb'
      exact thunk_depth (hb b0 hb0 hne)

end

theorem outcome_depth {n : Nat} {o : Outcome} (h : o.DepthLE n) : (rO fk o).DepthLE n := by
  cases o with
  | val v => exact value_depth (fk := fk) h
  | violation => trivial

/-! ## Premises on outcomes and places -/

theorem isElement_rP (π : Place) : (rP fk π).IsElement ↔ π.IsElement := by
  simp [Place.IsElement, rP]

theorem rReq_present_iff (r : Requirement) : rReq fk r = .present ↔ r = .present := by
  cases r <;> simp [rReq]

theorem hasPresent_rO (o : Outcome) : (rO fk o).HasPresent ↔ o.HasPresent := by
  simp only [Outcome.HasPresent, sources_rO, List.mem_map]
  constructor
  · rintro ⟨s, ⟨s0, hs0, rfl⟩, hs⟩
    exact ⟨s0, hs0, (rReq_present_iff _).1 hs⟩
  · rintro ⟨s, hs, hp⟩
    exact ⟨rS fk s, ⟨s, hs, rfl⟩, (rReq_present_iff _).2 hp⟩

theorem rigid_rO {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : ∀ v, rO fk o = .val v → v.Rigid := by
  intro v hov
  cases o with
  | val v0 =>
    simp only [rO_val, Outcome.val.injEq] at hov
    subst hov
    have := hv v0 rfl
    rw [rigid_rV fk this]
    exact this
  | violation => simp [rO] at hov

theorem oO_rigid {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : oO K o := by
  intro v hov
  exact rigid_oV K (hv v hov)

theorem apart_rO (hk : ∀ k, fk (fk k) = k) {o₁ o₂ : Outcome} (h : o₁.Apart o₂) :
    (rO fk o₁).Apart (rO fk o₂) := by
  obtain ⟨hne, hr⟩ := h
  refine ⟨fun he => hne (rO_inj hk he), ?_⟩
  rcases hr with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
  · exact Or.inl ⟨v, by rw [rO_val, rigid_rV fk hv], hv⟩
  · exact Or.inr ⟨v, by rw [rO_val, rigid_rV fk hv], hv⟩

theorem reads_rT (t : Thunk) : (rT fk t).reads = t.reads.map (rP fk) := by
  cases t <;> rfl

theorem reads_own {t : Thunk} (ht : oT K t) : ∀ r ∈ t.reads, oP K r := by
  cases t with
  | ready => simp [Thunk.reads]
  | pending e Φ => simpa [Thunk.reads, oP] using ht

/-! ## Keys of a `given` of a region -/

theorem keyOf_ren {c : Ctx} (hL : Laws c fk K) {Φ : Frame} (hΦ : oF K Φ) (l : Nat) (x : Key) :
    fk (Φ.keyOf l ++ x) = (rF fk Φ).keyOf l ++ x := by
  simp only [Frame.keyOf, rF_instance, rI_path, List.append_assoc]
  exact hL.app _ _ (oI_path K (oF_instance K hΦ))

theorem keyOf_K {c : Ctx} (hL : Laws c fk K) {Φ : Frame} (hΦ : oF K Φ) (l : Nat) (x : Key) :
    K (Φ.keyOf l ++ x) := by
  simp only [Frame.keyOf, List.append_assoc]
  exact hL.ext _ _ (oI_path K (oF_instance K hΦ))

theorem req_keyOf {c : Ctx} (hL : Laws c fk K) {Φ : Frame} (hΦ : oF K Φ) (l : Nat) :
    c.req (Φ.keyOf l) = none :=
  hL.req _ _ (oI_path K (oF_instance K hΦ))

theorem req_keyOf_rF {c : Ctx} (hL : Laws c fk K) {Φ : Frame} (hΦ : oF K Φ) (l : Nat) :
    c.req ((rF fk Φ).keyOf l) = none :=
  req_keyOf hL (oF_rF hL.keep hΦ) l

theorem argument_none {Φ : Frame} {l : Nat} (hb : Φ.instance.argument l = none) :
    (rF fk Φ).instance.argument l = none := by
  simp [rI_argument, hb]

theorem unsettled_ren {w : World} (hW : WLaws w fk K) {Φ : Frame} (hΦ : oF K Φ) {l : Nat} {T : Ty}
    (h : w.Unsettled Φ l T) : w.Unsettled (rF fk Φ) l T := by
  rcases h with hs | ⟨rv, f, hr, -⟩
  · exact Or.inl (hW.sup Φ l hΦ hs)
  · rw [req_keyOf hW.laws hΦ l] at hr
    cases hr

theorem supplied_ren {w : World} (hW : WLaws w fk K) {Φ : Frame} (hΦ : oF K Φ) {l : Nat} {T : Ty}
    {o : Outcome} (h : Supplied w.ctx w.rowLimit Φ l T o) :
    oO K o ∧ Supplied w.ctx w.rowLimit (rF fk Φ) l T (rO fk o) := by
  cases h with
  | shape =>
    refine ⟨oO_raise K _ _ _, ?_⟩
    rw [← raise_rF' _ Φ _ rfl]
    exact .shape
  | @rows dd hT hN =>
    have he := keyOf_ren hW.laws hΦ l [.position 0]
    have hK := keyOf_K hW.laws hΦ l [.position 0]
    refine ⟨?_, ?_⟩
    · rw [oO_val, oV_list]
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      simpa using hK
    · have hN' : Key.rows ((rF fk Φ).keyOf l ++ [.position 0]) ≤ w.rowLimit := by
        rw [← he, hW.rows _ hK]
        exact hN
      have := Supplied.rows (c := w.ctx) (Φ := rF fk Φ) (l := l) hT hN'
      rw [← he] at this
      simpa using this

/-! ## The flow of a read into a value -/

theorem flows_ren {π ρ : Place} (h : π.Flows ρ) : (rP fk π).Flows (rP fk ρ) := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Ψ, e'⟩ := ρ
  cases e with
  | given l fb =>
    simp only [Place.Flows] at h
    obtain ⟨e0, Ψ0, ha, hρ⟩ := h
    simp only [Place.mk.injEq] at hρ
    obtain ⟨rfl, rfl⟩ := hρ
    simp only [Place.Flows, rP_mk]
    exact ⟨e', rF fk Ψ, by rw [rF_instance, rI_argument, ha]; rfl, rfl⟩
  | product l b =>
    simp only [Place.Flows] at h
    obtain ⟨hb, t, j, hΨ⟩ := h
    simp only [Place.Flows, rP_mk]
    exact ⟨hb, rT fk t, j, by rw [hΨ, rF_extend]⟩
  | choose d bs ty =>
    simp only [Place.Flows] at h
    obtain ⟨hΨ, h2⟩ := h
    subst hΨ
    simp only [Place.Flows, rP_mk]
    exact ⟨by trivial, h2⟩
  | name _ | binder _ => simp [Place.Flows]
  | append _ _ | range _ _ =>
    simp only [Place.Flows, rP_mk, Place.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | filter _ _ | sort _ _ _ | top _ _ | index _ | lower _ | upper _ =>
    simp only [Place.Flows, rP_mk, Place.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ => simp [Place.Flows] at h

end Ren

end Lemma.Ir
