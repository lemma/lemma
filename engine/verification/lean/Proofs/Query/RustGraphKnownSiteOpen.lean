module
public import Proofs.Query.RustGraphKnownParts
public import Proofs.Query.RustGraphKnownEdges
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Order
public import Proofs.QueryFinitePatternBase
public import Proofs.QueryClosureKnown
public import Proofs.QueryStepFacts

/-! Part C6b of goal 5: the site walk of `consults_rows` as a part of the builder. The edges of
`site_edges` with the marks of `leads_to_units` are the site edges into definitions that lead to
the units (`edOk_of`), an application lowers the number of the definition (`ed_dnum`), and what
`site_walk` gives from node 0 is a walk part (`walk_part`): its runs those of the walk, its nodes
apart and closed, none of its runs back to node 0. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.QueryGraph Lemma.Link.RoomUnit

section EdOk

variable {c : Ctx} {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))}
  {lv : alloc.vec.Vec Bool} {U : Nat → Prop}

/-- **The edges of the Rust are the site edges into definitions that lead to the units**, from
`site_edges_seg_spec` and the marks of `leads_to_units`. -/
theorem edOk_of (hW : EdgesWf E lv)
    (hok : ∀ d v, E.val[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (happ : ∀ d n l f args, (Evidence.ofPlan c.prog c.ann).application d n =
      some (l, .apply f n args) → ∃ v, E.val[d]? = some v ∧ ∃ x ∈ v.val,
        (∃ nm : Usize, x.1 = .Application nm ∧ nm.val = n) ∧ x.2.val = f)
    (hlab : ∀ (d : Nat) (D : Definition) (l : Nat) (m : MemberDecl) (f : Nat),
      c.prog.definitions[d]? = some D → D.member l = some m → m.expr.IsGiven →
      (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) →
      ∃ v, E.val[d]? = some v ∧ ∃ x ∈ v.val, (∃ lab : Usize, x.1 = .Label lab ∧
        lab.val = l) ∧ x.2.val = f)
    (hlv : ∀ d b, lv.val[d]? = some b → (b = true ↔ Leads c U d)) :
    EdOk (Ed E lv) c U := by
  have htrue : ∀ (d : Nat) (v : alloc.vec.Vec (eval.heap.Seg × Usize)) (x : eval.heap.Seg × Usize),
      E.val[d]? = some v → x ∈ v.val →
      Leads c U x.2.val → lv.val[x.2.val]? = some true := by
    intro d v x hv hx hl
    have hlt := (hW.2 d v hv x hx).1
    obtain ⟨b, hb⟩ : ∃ b, lv.val[x.2.val]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by rw [hW.1]; exact hlt)⟩
    rw [hb, (hlv _ b hb).mpr hl]
  refine ⟨fun d n f => ⟨?_, ?_⟩, fun d l f => ⟨?_, ?_⟩⟩
  · rintro ⟨nm, rfl, v, fu, hv, hx, rfl, hl⟩
    rcases hok d v hv _ hx with ⟨nm', h1, l, args, h2⟩ | ⟨lab, D, m, h1, -⟩
    · simp only [eval.heap.Seg.Application.injEq] at h1
      subst h1
      exact ⟨⟨l, args, h2⟩, (hlv _ true hl).mp rfl⟩
    · cases h1
  · rintro ⟨⟨l, args, ha⟩, hf⟩
    obtain ⟨v, hv, ⟨s, fu⟩, hx, ⟨nm, h1, hnm⟩, rfl⟩ := happ d n l f args ha
    dsimp only at h1
    subst h1
    exact ⟨nm, hnm, v, fu, hv, hx, rfl, htrue d v (_, fu) hv hx hf⟩
  · rintro ⟨lu, rfl, v, fu, hv, hx, rfl, hl⟩
    rcases hok d v hv _ hx with ⟨nm', h1, -⟩ | ⟨lab, D, m, h1, hD, hm, hg, ht⟩
    · cases h1
    · simp only [eval.heap.Seg.Label.injEq] at h1
      subst h1
      exact ⟨Or.inr ⟨lu.val, D, m, rfl, hD, hm, hg, ht⟩, (hlv _ true hl).mp rfl⟩
  · rintro ⟨hse, hf⟩
    rcases hse with ⟨n, l', args, hs, -⟩ | ⟨l', D, m, hs, hD, hm, hg, ht⟩
    · cases hs
    · cases hs
      obtain ⟨v, hv, ⟨s, fu⟩, hx, ⟨lab, h1, hlab'⟩, rfl⟩ := hlab d D l m f hD hm hg ht
      dsimp only at h1
      subst h1
      exact ⟨lab, hlab', v, fu, hv, hx, rfl, htrue d v (_, fu) hv hx hf⟩

/-- **An application lowers the number of the definition.** -/
theorem ed_dnum (hsh : Shaped c.prog c.ann) (hsc : Scoped c.prog c.ann)
    (hok : ∀ d v, E.val[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x) :
    ∀ d n f, Ed E lv d (.Application n) f → c.prog.dnum c.ann f < c.prog.dnum c.ann d := by
  rintro d n f ⟨v, fu, hv, hx, rfl, -⟩
  rcases hok d v hv _ hx with ⟨nm, h1, l, args, h2⟩ | ⟨lab, D, m, h1, -⟩
  · obtain ⟨⟨f', args', he, happ⟩, -⟩ := QueryFinitePattern.finP_applies hsh h2
    simp only [Expr.apply.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact Program.dnum_lt hsc happ
  · cases h1

end EdOk

section Part

variable {b b' : eval.query.graph.GraphBuilder} {A0 : Built} {root : Nat}
  {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {lv : alloc.vec.Vec Bool} {Lr : Nat}
  {sel : Nat → Nat → Prop}

/-- **What the site walk from node 0 gives, as a part**: the builder after it stands for the runs
before and those of a walk part, whose nodes lie between the node counts before and after; the
ends are those before, or the end node after it is new. -/
theorem walk_part {dn : Nat → Nat} (hdn : ∀ d n f, Ed E lv d (.Application n) f → dn f < dn d)
    (hA0 : ∀ e ∈ A0.ends, EN b e) {maxRows : Nat} (hW : WalkOut b A0 0 root E lv Lr maxRows sel b') :
    ∃ w : WPart, ∃ Es : List Nat, BuilderRep b' ⟨A0.runs ++ w.runs, Es⟩ ∧
      WPartOk root Lr ⟨A0.runs ++ w.runs, Es⟩ w ∧ w.Ed = Ed E lv ∧ w.sel = sel ∧
      w.lo = b.nodes.val ∧ w.hi = b'.nodes.val ∧ b.nodes.val ≤ b'.nodes.val ∧
      (Es = A0.ends ∨ ∃ e, EN b' e ∧ e ∉ A0.ends ∧ Es = A0.ends ++ [e]) ∧
      (∀ e, e ∈ Es ↔ EN b' e) ∧
      (∀ x y z, ¬ (x = 1 ∧ y = 0 ∧ z = 0) → keyGet b'.keys x y z = keyGet b.keys x y z) ∧
      (∀ e, EN b e → EN b' e) ∧ (∀ e, EN b' e → EN b e ∨ b.nodes.val ≤ e) ∧
      b'.nodes.val + ne b' ≤ b.nodes.val + ne b + 2 * wsum E (box E maxRows) ∧
      b'.keys.entries.val.length + ne b' ≤ b.keys.entries.val.length + ne b ∧
      b'.edges.val.length ≤ b.edges.val.length + 3 * wsum E (box E maxRows) ∧
      b'.pats.val.length ≤ b.pats.val.length + 3 * wsum E (box E maxRows) := by
  obtain ⟨ta, tf, R, Es, s, hc, hR, hap, hcl, hB, hsT, hreach⟩ := hW
  obtain ⟨hB1, hB2, hB3, hB4, -, -⟩ := hB
  have hEs : ∀ e, e ∈ Es ↔ EN b' e := by
    intro e
    rw [hc.esm]
    exact ⟨fun h => h.elim (fun h => hc.en0 e (hA0 e h)) id, Or.inr⟩
  have hen : (· ∈ Es) = EN b' := funext fun e => propext (hEs e)
  refine ⟨⟨Ed E lv, sel, Mk ta, Nk tf, R, b.nodes.val, b'.nodes.val⟩, Es, hc.rep, ⟨?_, ?_, ?_,
    hc.root, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, hc.n0, hc.es, hEs, hc.keys, hc.en0, hc.enl,
    by omega, hB2, by omega, by omega⟩
  · intro q; dsimp only; rw [hen]; exact hR q
  · dsimp only; rw [hen]; exact hap
  · dsimp only; rw [hen]; exact hcl
  · intro d r x hx
    obtain ⟨-, -, h1, h2⟩ := hc.mkb d r x hx
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, h1⟩
  · intro x l a ha
    obtain ⟨h1, h2, -⟩ := hc.nk x l a ha
    exact ⟨h1, h2⟩
  · intro q hq h0
    have hr := (hR q).mp hq
    cases hr with
    | @app d r x f y n hx he hy =>
      dsimp only at h0
      subst h0
      obtain ⟨rfl, rfl⟩ := hc.mk_inj _ _ _ _ _ hy hc.root
      obtain ⟨p, hp⟩ := hreach d 0 x hx
      exact no_return hdn hp he
    | fin hx he hs he' =>
      dsimp only at h0
      subst h0
      exact hap.en_mk _ _ _ he' hc.root
    | lab hx he hr ha =>
      dsimp only at h0
      subst h0
      exact hap.nk_mk _ _ _ _ _ ha hc.root
    | pos hx he hr ha hy =>
      dsimp only at h0
      subst h0
      have := (hc.mk_inj _ _ _ _ _ hy hc.root).2
      omega

end Part

section Obligations

/-- **No edge of a closure goes to node 0**: the base of its target is a root of a list of rows,
which ends in position 0, and the base of node 0 is empty. -/
theorem closed_edge0 {w : World} {cl : AClosed} {π₀ : Place} {kind : ClosureKind}
    {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat}
    (h : ClosedCore w cl π₀ kind time etime) : ∀ e ∈ cl.edges, e.2.2 ≠ 0 := by
  intro e he h0
  obtain ⟨dd, -, hc⟩ := h.edgeRoot e he
  obtain ⟨q, l, hq⟩ := hc.root2.shape
  rw [h0, h.base0] at hq
  simp at hq

/-- **A key the request supplies is not empty and has no position 0.** -/
theorem req_key_ok {c : Ctx} (hI : ∃ N, c.Intake N) {k : Key} (h : c.req k ≠ none) :
    k ≠ [] ∧ Segment.position 0 ∉ k := by
  refine ⟨?_, QuerySimGiven.no_zero_of_req hI h⟩
  obtain ⟨N, hN⟩ := hI
  obtain ⟨p, l, -, -, -, rfl, -⟩ := hN.1 k h
  simp

end Obligations

end Lemma.Link.QueryGraphKnown
