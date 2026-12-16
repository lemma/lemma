module
public import Proofs.Machine.PlaceCost

/-! The shape of a place of an answer costs at most `2 * largest` cells. An
application has at most `largest` arguments and a unit at most `largest` factors (`TooLarge`: no
occurrence has more operands), and the frame of an occurrence has a binder for each list operator with a
body that encloses it, which are distinct occurrences of its definition, at most `largest` of them
together (`TooLarge`: the occurrences of a list operator with a body). -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- A child of an occurrence: its occurrences follow the occurrence in the list of the root, after
the occurrences of the list operators with a body that enclose it. -/
theorem occFuel_child_sublist {e : Expr} {n F : Nat} {b : Bool} {a : Ann}
    {ch L : List (Expr × Nat × Bool × Ann)} (hn : SizeOf.sizeOf e < n)
    (hs : (ch ++ Expr.occFuel n F b a e).Sublist L) {c : Expr × Ann × Nat × Bool}
    (hc : c ∈ Expr.children F b a e) :
    ∃ n', SizeOf.sizeOf c.1 < n' ∧
      (ch ++ (e, F, b, a) :: Expr.occFuel n' c.2.2.1 c.2.2.2 c.2.1 c.1).Sublist L := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsz := Expr.children_size hc
  refine ⟨k, by omega, ?_⟩
  rw [Expr.occFuel_succ] at hs
  refine List.Sublist.trans ?_ hs
  refine List.Sublist.append_left (List.Sublist.cons_cons _ ?_) ch
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem hc)

/-- The list operators with a body that enclose an occurrence: occurrences of a root of its
definition, at least as many as the binders of its scope, before its own occurrences. -/
theorem occ_chain {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d,
      ∃ (n F : Nat) (b : Bool) (ch : List (Expr × Nat × Bool × Ann)),
        SizeOf.sizeOf e < n ∧ (ch ++ Expr.occFuel n F b a e).Sublist (Expr.occ 0 r.2 r.1) ∧
        (∀ x ∈ ch, x.1.bodyOp?.isSome) ∧ Γ.binders.length ≤ ch.length := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    refine ⟨D, hD, (m.expr, A.member d m.label), ?_, SizeOf.sizeOf m.expr + 1, 0, false, [],
      by omega, by simp [Expr.occ], by simp, by simp⟩
    exact Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩)
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @size D t r hD ht hr =>
    intro _
    refine ⟨D, hD, (r.size, A.size d t.measure r.name), ?_, SizeOf.sizeOf r.size + 1, 0, false, [],
      by omega, by simp [Expr.occ], by simp, by simp⟩
    exact Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩)
  | @part Γ ns e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, hD, r, hr, n, F, b, ch, hsz, hs, hch, hlen⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨⟨cp, ca, cF, cb⟩, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
    obtain ⟨n', hn', hs'⟩ := occFuel_child_sublist hsz hs hc
    simp only at h1 h2 hn' hs'
    subst h1 h2
    exact ⟨D, hD, r, hr, n', cF, cb, ch, hn',
      List.Sublist.trans (List.Sublist.append_left (List.sublist_cons_self _ _) ch) hs', hch, hlen⟩
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, n, F, bb, ch, hsz, hs, hch, hlen⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨n', hn', hs'⟩ := occFuel_child_sublist hsz hs
      (FramesSitedProof.children_operand (F := F) (b := bb) hb hp)
    exact ⟨D, hD, r, hr, n', F, bb, ch, hn',
      List.Sublist.trans (List.Sublist.append_left (List.sublist_cons_self _ _) ch) hs', hch, hlen⟩
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, n, F, bb, ch, hsz, hs, hch, hlen⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨n', hn', hs'⟩ := occFuel_child_sublist hsz hs
      (FramesSitedProof.children_body (F := F) (b := bb) hb hp)
    refine ⟨D, hD, r, hr, n', al.total + F, true, ch ++ [(e, F, bb, a)], hn', ?_, ?_, ?_⟩
    · simpa using hs'
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hch x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        simp [hb]
    · simp only [Scope.push, List.length_cons, List.length_append]
      omega
  | @fallback Γ ns l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, n, F, b, ch, hsz, hs, hch, hlen⟩ := ih (by simp [Expr.IsSizeOf])
    have hp' : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨⟨cp, ca, cF, cb⟩, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp'
    obtain ⟨n', hn', hs'⟩ := occFuel_child_sublist hsz hs hc
    simp only at h1 h2 hn' hs'
    subst h1 h2
    exact ⟨D, hD, r, hr, n', cF, cb, ch, hn',
      List.Sublist.trans (List.Sublist.append_left (List.sublist_cons_self _ _) ch) hs', hch, hlen⟩

/-- Each frame is local to one definition, so its binders only require the
body operators from that definition. -/
def ShapesWithin (P : Program) (A : Annotations) (limit : Nat) : Prop :=
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
    (∀ o ∈ D.occs A d 0, o.1.operandCount ≤ limit) ∧
    ((D.occs A d 0).filter fun o => o.1.bodyOp?.isSome).length ≤ limit

theorem shapesWithin_plan {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    ShapesWithin c.prog A largest := by
  intro d D hD
  have hsmall := hS.planned.hsmall
  unfold TooLarge at hsmall
  constructor
  · intro o ho
    by_contra hlt
    exact hsmall (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, D, hD,
      Or.inr (Or.inr (Or.inl ⟨o, ho, by omega⟩))⟩))))
  · have hmem : (D, d) ∈ c.prog.definitions.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hD
    have hsum : ((D.occs A d 0).filter fun o => o.1.bodyOp?.isSome).length ≤
        ((c.prog.definitions.zipIdx).map fun p =>
          ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : Definition × Nat =>
        ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length) hmem)
    have : ¬ largest < ((c.prog.definitions.zipIdx).map fun p =>
        ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum :=
      fun hlt => hsmall (Or.inr (Or.inr (Or.inr (Or.inl hlt))))
    omega

theorem occ_shape {P : Program} {A : Annotations} {limit : Nat} (bounds : ShapesWithin P A limit)
    {d : Nat} {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a)
    (hne : ¬ e.IsSizeOf) : e.operandCount ≤ limit ∧ Γ.binders.length ≤ limit := by
  obtain ⟨D, hD, r, hr, n, F, b, ch, hsz, hs, hch, hlen⟩ := occ_chain h hne
  have hocc : (Expr.occ 0 r.2 r.1).Sublist (D.occs A d 0) := by
    unfold Definition.occs
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hr)
  have hall := List.Sublist.trans hs hocc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hhead : (e, F, b, a) ∈ D.occs A d 0 := by
    refine hall.subset (List.mem_append_right _ ?_)
    rw [Expr.occFuel_succ]
    exact List.mem_cons_self
  obtain ⟨operands, bodies⟩ := bounds d D hD
  refine ⟨operands _ hhead, ?_⟩
  · have hchs : ch.Sublist (D.occs A d 0) :=
      List.Sublist.trans (List.sublist_append_left _ _) hall
    have hf : ch.length ≤ ((D.occs A d 0).filter fun o => o.1.bodyOp?.isSome).length := by
      have h1 := (hchs.filter (fun o => o.1.bodyOp?.isSome)).length_le
      have h2 : ch.filter (fun o => o.1.bodyOp?.isSome) = ch := List.filter_eq_self.mpr hch
      rw [h2] at h1
      exact h1
    omega

/-- An occurrence of a planned program has at most `largest` operands, and its scope at most
`largest` binders. -/
theorem occ_small {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat} {Γ : Scope}
    {ns : List Nat} {e : Expr} {a : Ann} (h : Occ c.prog A d Γ ns e a) (hne : ¬ e.IsSizeOf) :
    e.operandCount ≤ largest ∧ Γ.binders.length ≤ largest := by
  exact occ_shape (shapesWithin_plan hS) h hne

theorem shapeCost_le_limit {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {E : List Entry}
    (hE : IsAnswer c E) (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    {limit : Nat} (bounds : ShapesWithin c.prog c.ann limit) :
    ∀ e ∈ E, shapeCost e.place ≤ 2 * limit := by
  intro e he
  rcases framed_all' hS hE hall e he with ⟨d, Γ, a, ns, hF, ho, -⟩ | ⟨m, u, j, hp, -⟩
  · unfold shapeCost
    split
    · rename_i f n args hx
      rw [hx] at ho
      obtain ⟨h1, h2⟩ := occ_shape bounds ho (by simp [Expr.IsSizeOf])
      simp [Expr.operandCount, Expr.parts] at h1
      cases hF with
      | mk hw hi hd hl hn hb =>
        have : e.place.frame.positions.length = e.place.frame.binders.length := by
          simp [Frame.positions, Frame.binders]
        omega
    · rename_i fs hx
      rw [hx] at ho
      obtain ⟨h1, -⟩ := occ_shape bounds ho (by simp [Expr.IsSizeOf])
      simp [Expr.operandCount, Expr.parts] at h1
      omega
    · omega
  · rw [hp]
    simp [shapeCost]

theorem shapeCostOk_answer {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {E : List Entry}
    (hE : IsAnswer c E) (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) :
    ShapeCostOk E := by
  exact shapeCost_le_limit hS hE hall (shapesWithin_plan hS)

end Lemma.Machine
