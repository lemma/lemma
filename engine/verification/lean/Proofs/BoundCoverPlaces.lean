module
public import Proofs.BoundCoverVal4

/-! The cover of the answer (`Program.bound`): the places of the nodes of the roots are closed under
the parts of an expression, the members of an instance, the sizes and the applications. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-! ## Frames of nodes: what the flags say -/

theorem kids_flag_true {M : Memo} {S : Finset Frame} {F : Nat} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (h : c ∈ Expr.kids M S F true a e) :
    c.2.2.2.1 = true := by
  unfold Expr.kids at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; rfl

theorem kids_flag_false {M : Memo} {S : Finset Frame} {F : Nat} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (h : c ∈ Expr.kids M S F false a e)
    (hf : c.2.2.2.1 = false) : c.2.2.2.2 = S := by
  unfold Expr.kids at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rfl
      · simp at hf
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; rfl

theorem occS_flag_true (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (a : Ann) (e : Expr)
    (n : Expr × Nat × Bool × Ann × Finset Frame), n ∈ Expr.occS M k S F true a e →
    n.2.2.1 = true
  | 0, S, F, a, e, n, h => by simp [Expr.occS] at h
  | k + 1, S, F, a, e, n, h => by
    rw [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨c, hc, hn⟩ := List.mem_flatMap.mp h
      have := kids_flag_true hc
      rw [this] at hn
      exact occS_flag_true M k _ _ _ _ n hn

theorem occS_flag_false (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (a : Ann) (e : Expr)
    (n : Expr × Nat × Bool × Ann × Finset Frame), n ∈ Expr.occS M k S F false a e →
    n.2.2.1 = false → n.2.2.2.2 = S
  | 0, S, F, a, e, n, h, _ => by simp [Expr.occS] at h
  | k + 1, S, F, a, e, n, h, hn => by
    rw [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨c, hc, hn'⟩ := List.mem_flatMap.mp h
      cases hb : c.2.2.2.1
      · rw [hb] at hn'
        rw [occS_flag_false M k _ _ _ _ n hn' hn]
        exact kids_flag_false hc hb
      · rw [hb] at hn'
        have := occS_flag_true M k _ _ _ _ n hn'
        rw [this] at hn
        simp at hn

theorem children_Fmap (F F' : Nat) (b : Bool) (a : Ann) (e : Expr) :
    (Expr.children F b a e).map (fun c => (c.1, c.2.1, c.2.2.2)) =
      (Expr.children F' b a e).map (fun c => (c.1, c.2.1, c.2.2.2)) := by
  unfold Expr.children
  split
  · split
    · simp
    · simp
  · simp

theorem occFuel_Fmap : ∀ (k : Nat) (F F' : Nat) (b : Bool) (a : Ann) (e : Expr),
    (Expr.occFuel k F b a e).map (fun o => (o.1, o.2.2)) =
      (Expr.occFuel k F' b a e).map (fun o => (o.1, o.2.2))
  | 0, F, F', b, a, e => by simp [Expr.occFuel]
  | k + 1, F, F', b, a, e => by
    have key : ∀ G : Nat → Nat, ∀ x : Expr × Ann × Nat × Bool,
        ((Expr.occFuel k x.2.2.1 x.2.2.2 x.2.1 x.1).map fun o => (o.1, o.2.2)) =
          ((Expr.occFuel k (G 0) x.2.2.2 x.2.1 x.1).map fun o => (o.1, o.2.2)) :=
      fun G x => occFuel_Fmap k _ _ _ _ _
    have h1 := children_Fmap F F' b a e
    simp only [Expr.occFuel_succ, List.map_cons, List.map_flatMap, List.cons.injEq, true_and]
    have e1 : ∀ (F0 : Nat),
        ((Expr.children F0 b a e).flatMap fun c =>
          (Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1).map fun o => (o.1, o.2.2)) =
        ((Expr.children F0 b a e).map fun c => (c.1, c.2.1, c.2.2.2)).flatMap fun x =>
          (Expr.occFuel k 0 x.2.2 x.2.1 x.1).map fun o => (o.1, o.2.2) := by
      intro F0
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro c _
      exact occFuel_Fmap k _ _ _ _ _
    rw [e1 F, e1 F', h1]

/-! ## The places of the nodes -/

theorem occS_map_mem (M : Memo) (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr) {o : Expr × Nat × Bool × Ann} (ho : o ∈ Expr.occFuel k F b a e) :
    ∃ n ∈ Expr.occS M k S F b a e, (n.1, n.2.1, n.2.2.1, n.2.2.2.1) = o := by
  rw [← occS_map M k S F b a e] at ho
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ho
  exact ⟨n, hn, rfl⟩

variable {P : Program} {A : Annotations} {N : Nat} {M : Memo} {I : Nat → Finset Instance}

theorem Shaped.root {hsh : Shaped P A} {d : Nat} {D : Definition} (hD : P.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) : Ann.Fits ro.2.2 ro.2.1 :=
  hsh d D hD ro.2 (List.mem_map.mpr ⟨ro, hro, rfl⟩)

theorem rootPlaces_intro {d : Nat} {D : Definition} {ro : Option Nat × Expr × Ann}
    {n : Expr × Nat × Bool × Ann × Finset Frame} (hD : P.definitions[d]? = some D)
    (hro : ro ∈ D.rootsOf A d) (hn : n ∈ rootNodes M (I d) (P.framesOf A N d) ro) {Φ : Frame}
    (hΦ : Φ ∈ n.2.2.2.2) : (⟨Φ, n.1⟩ : Place) ∈ rootPlaces P A N M I :=
  mem_rootPlaces.mpr ⟨d, D, ro, n, hD, hro, hn, Φ, hΦ, rfl⟩

/-- A part of an expression of a node, with no body, is a place of a node with the same frames. -/
theorem rootPlaces_part (hsh : Shaped P A) {Φ : Frame} {e : Expr}
    (h : (⟨Φ, e⟩ : Place) ∈ rootPlaces P A N M I) (hb : e.bodyOp? = none) {x : Expr}
    (hx : x ∈ e.parts) : (⟨Φ, x⟩ : Place) ∈ rootPlaces P A N M I := by
  obtain ⟨d, D, ro, n, hD, hro, hn, Φ', hΦ', hπ⟩ := mem_rootPlaces.mp h
  obtain ⟨rfl, rfl⟩ : Φ = Φ' ∧ e = n.1 := by
    simp only [Place.mk.injEq] at hπ; exact hπ
  obtain ⟨hF, hk⟩ := rootNodes_closed M (I d) _ ro (Shaped.root (hsh := hsh) hD hro) n hn
  obtain ⟨ax, hax⟩ := kids_other (M := M) (S := n.2.2.2.2) (F := n.2.1) (b := n.2.2.1) hb hF hx
  exact rootPlaces_intro hD hro (hk _ hax) hΦ'

theorem rootPlaces_operand (hsh : Shaped P A) {Φ : Frame} {e l bd : Expr}
    (h : (⟨Φ, e⟩ : Place) ∈ rootPlaces P A N M I) (hb : e.bodyOp? = some (l, bd)) :
    (⟨Φ, l⟩ : Place) ∈ rootPlaces P A N M I := by
  obtain ⟨d, D, ro, n, hD, hro, hn, Φ', hΦ', hπ⟩ := mem_rootPlaces.mp h
  obtain ⟨rfl, rfl⟩ : Φ = Φ' ∧ e = n.1 := by
    simp only [Place.mk.injEq] at hπ; exact hπ
  obtain ⟨hF, hk⟩ := rootNodes_closed M (I d) _ ro (Shaped.root (hsh := hsh) hD hro) n hn
  obtain ⟨al, ab, -, hkids⟩ := kids_body (M := M) (S := n.2.2.2.2) (F := n.2.1) (b := n.2.2.1) hb hF
  have := hk (l, al, n.2.1, n.2.2.1, n.2.2.2.2) (by rw [hkids]; simp)
  exact rootPlaces_intro hD hro this hΦ'

theorem rootPlaces_body (hsh : Shaped P A) {Φ : Frame} {e l bd : Expr}
    (h : (⟨Φ, e⟩ : Place) ∈ rootPlaces P A N M I) (hb : e.bodyOp? = some (l, bd)) {v : Value}
    {ts : List Thunk} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) {j : Nat}
    {t : Thunk} (ht : ts[j]? = some t) :
    (⟨Φ.extend e t (j + 1), bd⟩ : Place) ∈ rootPlaces P A N M I := by
  obtain ⟨d, D, ro, n, hD, hro, hn, Φ', hΦ', hπ⟩ := mem_rootPlaces.mp h
  obtain ⟨rfl, rfl⟩ : Φ = Φ' ∧ e = n.1 := by
    simp only [Place.mk.injEq] at hπ; exact hπ
  obtain ⟨hF, hk⟩ := rootNodes_closed M (I d) _ ro (Shaped.root (hsh := hsh) hD hro) n hn
  obtain ⟨al, ab, -, hkids⟩ := kids_body (M := M) (S := n.2.2.2.2) (F := n.2.1) (b := n.2.2.1) hb hF
  have := hk (bd, ab, al.total + n.2.1, true, bodyFrames M n.1 l n.2.2.2.2) (by rw [hkids]; simp)
  refine rootPlaces_intro hD hro this ?_
  show Φ.extend n.1 t (j + 1) ∈ bodyFrames M n.1 l n.2.2.2.2
  unfold bodyFrames
  refine Finset.mem_biUnion.mpr ⟨Φ, hΦ', ?_⟩
  rw [hl]
  simp only [hv]
  refine List.mem_toFinset.mpr (List.mem_mapIdx.mpr ⟨j, (List.getElem?_eq_some_iff.mp ht).1, ?_⟩)
  have := (List.getElem?_eq_some_iff.mp ht).2
  rw [this]

theorem rootPlaces_member_of_mem {j : Instance} {D : Definition} {m : MemberDecl}
    (hj : j ∈ I j.definition) (hD : P.definitions[j.definition]? = some D)
    (hmem : m ∈ D.members) : (⟨j.frame m.label, m.expr⟩ : Place) ∈ rootPlaces P A N M I := by
  have hro : ((some m.label, m.expr, A.member j.definition m.label) :
      Option Nat × Expr × Ann) ∈ D.rootsOf A j.definition := by
    unfold Definition.rootsOf
    exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  exact rootPlaces_intro (P := P) (A := A) (N := N) (M := M) (I := I) hD hro
    (rootNodes_head M (I j.definition) (P.framesOf A N j.definition) _)
    (Φ := j.frame m.label) (by
      show _ ∈ rootFrames (I j.definition) (some m.label)
      unfold rootFrames
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩)

theorem rootPlaces_member {j : Instance} {D : Definition} {m : MemberDecl} {l : Nat}
    (hj : j ∈ I j.definition) (hD : P.definitions[j.definition]? = some D)
    (hm : D.member l = some m) : (⟨j.frame l, m.expr⟩ : Place) ∈ rootPlaces P A N M I := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have := rootPlaces_member_of_mem (P := P) (A := A) (N := N) (M := M) (I := I) hj hD hmem
  rw [hlab] at this
  exact this

theorem rootPlaces_size {j : Instance} {D : Definition} {mm u : Nat} {e : Expr}
    (hj : j ∈ I j.definition) (hD : P.definitions[j.definition]? = some D)
    (he : D.size mm u = some e) : (⟨j.sizeFrame, e⟩ : Place) ∈ rootPlaces P A N M I := by
  obtain ⟨t, r, ht, hr, rfl, rfl, rfl⟩ := Definition.size_spec he
  have hro : ((none, r.size, A.size j.definition t.measure r.name) :
      Option Nat × Expr × Ann) ∈ D.rootsOf A j.definition := by
    unfold Definition.rootsOf
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  exact rootPlaces_intro (P := P) (A := A) (N := N) (M := M) (I := I) hD hro
    (rootNodes_head M (I j.definition) (P.framesOf A N j.definition) _)
    (Φ := j.sizeFrame) (by
      show _ ∈ rootFrames (I j.definition) none
      unfold rootFrames
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩)

theorem rootPlaces_app {ev : Evidence} (hag : ev.Agrees P A) {d n : Nat} {l : Option Nat}
    {e : Expr} (he : ev.application d n = some (l, e)) {i : Instance}
    (hi : i ∈ I d) : (⟨i.frameOf l, e⟩ : Place) ∈ rootPlaces P A N M I := by
  obtain ⟨D, hD, r, hr, rfl, o, ho, hb, rfl, -⟩ := (hag.2.2 d n l e).1 he
  unfold Expr.occ at ho
  have h1 : (o.1, o.2.2) ∈ (Expr.occFuel (SizeOf.sizeOf r.2.1 + 1) 0 false r.2.2 r.2.1).map
      (fun o => (o.1, o.2.2)) := List.mem_map.mpr ⟨o, ho, rfl⟩
  rw [occFuel_Fmap _ 0 (P.framesOf A N d)] at h1
  obtain ⟨o', ho', hoo⟩ := List.mem_map.mp h1
  obtain ⟨n', hn', hnn⟩ := occS_map_mem M (SizeOf.sizeOf r.2.1 + 1) (rootFrames (I d) r.1)
    (P.framesOf A N d) false r.2.2 r.2.1 ho'
  have hb' : n'.2.2.1 = false := by
    have := congrArg (fun x => x.2.2.1) hnn
    simp only at this
    rw [this]
    have := congrArg (fun x => x.2.1) hoo
    simp only at this
    rw [this]
    exact hb
  have hS : n'.2.2.2.2 = rootFrames (I d) r.1 := occS_flag_false M _ _ _ _ _ n' hn' hb'
  have h1 : n'.1 = o.1 := by
    have := congrArg (fun x => x.1) hnn
    simp only at this
    rw [this]
    have := congrArg (fun x => x.1) hoo
    simpa using this
  have := rootPlaces_intro (P := P) (A := A) (N := N) (M := M) (I := I) hD hr
    (n := n') hn' (Φ := i.frameOf r.1) (by
      rw [hS]
      unfold rootFrames
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  rw [h1] at this
  exact this

end BoundProof

end Lemma.Ir
