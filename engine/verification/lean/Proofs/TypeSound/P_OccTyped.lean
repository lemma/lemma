module
public import Proofs.TypeSound.Spec

/-! Every occurrence is typed in its scope. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem zip_of_mem {α β : Type} {l : List α} {m : List β} {p : α} (hp : p ∈ l)
    (hl : l.length = m.length) : ∃ q, (p, q) ∈ l.zip m := by
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  refine ⟨m[i]'(by omega), ?_⟩
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp [hpi]⟩

/-- A part of an expression that holds no binder is typed in the scope of the expression. -/
theorem parts_typed {P : Program} {Γ : Scope} {e : Expr} {T : Ty} {p : Expr}
    (h : TypedP P Γ e T) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hp : p ∈ e.parts) :
    ∃ T', Typed P Γ p T' := by
  · cases h with
    | given => exact (hg trivial).elim
    | apply ha hb =>
      simp only [Expr.parts, List.mem_map] at hp
      obtain ⟨a, haa, rfl⟩ := hp
      obtain ⟨⟨T1, hT1⟩, -⟩ := ha a haa
      exact ⟨T1, hb a haa T1 hT1⟩
    | @unit fs ss _ _ hss hi _ _ _ _ =>
      simp only [Expr.parts, List.mem_map] at hp
      obtain ⟨f, hf, rfl⟩ := hp
      obtain ⟨q, hq⟩ := zip_of_mem hf hss.symm
      exact ⟨_, hi _ hq⟩
    | @prim op es ts E hl hts _ _ =>
      simp only [Expr.parts] at hp
      obtain ⟨q, hq⟩ := zip_of_mem hp hl
      exact ⟨_, hts _ hq⟩
    | range hlo hhi =>
      simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨_, hlo⟩, ⟨_, hhi⟩]
    | lower h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | upper h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | member hx he =>
      simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨_, hx⟩, ⟨_, he⟩]
    | and h => exact ⟨_, h p hp⟩
    | or h => exact ⟨_, h p hp⟩
    | choose hd hc hb =>
      simp only [Expr.parts, List.mem_cons, List.mem_flatMap] at hp
      rcases hp with rfl | ⟨b, hbm, hpb⟩
      · exact ⟨_, hd⟩
      · simp only [List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        exacts [⟨_, hc b hbm⟩, ⟨_, hb b hbm⟩]
    | list h => exact ⟨_, h p hp⟩
    | append ha hb =>
      simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨_, ha⟩, ⟨_, hb⟩]
    | top hl hc =>
      simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨_, hl⟩, ⟨_, hc⟩]
    | first h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | last h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | unique h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | index h => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, h⟩
    | project he => simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨_, he⟩
    | @lookup t ks s ps ht hl hk _ =>
      simp only [Expr.parts, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, ht⟩
      · obtain ⟨q, hq⟩ := zip_of_mem hp hl
        exact ⟨_, hk _ hq⟩
    | violate hl h =>
      simp only [Expr.parts] at hp
      obtain ⟨q, hq⟩ := zip_of_mem hp hl.symm
      exact ⟨_, h _ hq⟩
    | map => simp [Expr.bodyOp?] at hn
    | filter => simp [Expr.bodyOp?] at hn
    | sort => simp [Expr.bodyOp?] at hn
    | find => simp [Expr.bodyOp?] at hn
    | any => simp [Expr.bodyOp?] at hn
    | all => simp [Expr.bodyOp?] at hn
    | sum => simp [Expr.bodyOp?] at hn
    | product => simp [Expr.bodyOp?] at hn
    | _ => simp [Expr.parts] at hp

/-- A list operator with a body: its operand has a list type, and its body is typed with a binder of
the type of an element of some such type. -/
theorem bodyOp_typed {P : Program} {Γ : Scope} {e l b : Expr} {T : Ty} (h : TypedP P Γ e T)
    (hb : e.bodyOp? = some (l, b)) :
    ∃ E0 T0, Typed P Γ l (.list E0) ∧ Typed P (Γ.push (.elem E0)) b T0 := by
  cases h <;> simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> first | exact ⟨_, _, ‹_›, ‹_›⟩

/-- Every occurrence is typed in its scope. -/
theorem WellTyped.occ {P : Program} {A : Annotations} (typed : WellTyped P A)
    {d : Nat} {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    ¬ e.IsSizeOf → ∃ T, Typed P Γ e T := by
  induction h with
  | @member D m hD hm =>
    intro _
    exact ⟨_, (typed.2.2 _ D hD).2.1 m hm |>.2.2.2.1⟩
  | @size D t r hD ht hr =>
    intro _
    exact ⟨_, ((typed.2.2 _ D hD).2.2 t ht r hr).1⟩
  | sizeOf hD ht hr => intro h; exact absurd trivial h
  | @part Γ ns e p a pa ho hp hn hg ih =>
    intro hnp
    have hne : ¬ e.IsSizeOf := by
      intro hs
      cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
    obtain ⟨T, hT⟩ := ih hne
    obtain ⟨T', -, hP⟩ := Typed.principal hT
    exact parts_typed hP hn hg (List.of_mem_zip hp).1
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    intro _
    have hne : ¬ e.IsSizeOf := by
      intro hs
      cases e <;> simp [Expr.IsSizeOf, Expr.bodyOp?] at hs hb
    obtain ⟨T, hT⟩ := ih hne
    obtain ⟨T', -, hP⟩ := Typed.principal hT
    obtain ⟨E0, T0, hl, -⟩ := bodyOp_typed hP hb
    exact ⟨_, hl⟩
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih => intro _; exact ⟨_, hb'⟩
  | @fallback Γ ns l fb a pa f ho hp ih =>
    intro _
    obtain ⟨T0, hT0⟩ := ih (by simp [Expr.IsSizeOf])
    obtain ⟨T', -, hP⟩ := Typed.principal hT0
    cases hP with
    | given hT1 hf =>
      have hf' : fb = some f := by
        have := (List.of_mem_zip hp).1
        cases fb <;> simp_all
      exact ⟨_, hf f hf'⟩

theorem occTyped : OccTyped :=
  fun _ _ _ _ _ _ _ _ hS => fun h => hS.planned.haccepted.htyped.occ h

end Lemma.Ir
