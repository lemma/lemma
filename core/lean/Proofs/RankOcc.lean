module

public import Proofs.BoundTotalsStatic

/-! The occurrences of a place tied to its frame (`Ranked`): an occurrence with the ranks of the
operands of the list operators around it, and those operators themselves, so that the occurrences of
a place are only those whose operators are the ones its frame binds. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- `Occ` with what the ranking needs of the way down to the expression: the rank and the layer of
the operand of each list operator around it, the nearest first, and the operators themselves, and
the member whose expression it is in (none for a size). A place holds an occurrence of this kind
only when the operators are the ones its frame binds (`Frame.operators`). -/
inductive OccR (P : Program) (A : Annotations) :
    Nat → Scope → List Nat → List (Nat × Nat) → List Expr → Option Nat → Expr → Ann → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) :
      OccR P A d ⟨d, []⟩ [] [] [] (some m.label) m.expr (A.member d m.label)
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] [] none r.size (A.size d t.measure r.name)
  | sizeOf {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] [] none (.sizeOf t.measure r.name) (.node 0 0 0 0 [])
  | part {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e p : Expr} {a pa : Ann}
      (ho : OccR P A d Γ ns ops oe ow e a) (hp : (p, pa) ∈ e.parts.zip a.parts)
      (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) : OccR P A d Γ ns ops oe ow p pa
  | operand {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann}
      (ho : OccR P A d Γ ns ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) : OccR P A d Γ ns ops oe ow l al
  | body {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann} {E : Elem}
      (ho : OccR P A d Γ ns ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) (hT : Typed P Γ l (.list E)) {T₀ : Ty}
      (hty : Typed P (Γ.push (.elem E)) b T₀)
      (hrb : Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab) :
      OccR P A d (Γ.push (.elem E)) (0 :: ns) ((al.rank, al.layer) :: ops) (e :: oe) ow b ab
  | fallback {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {l : Nat} {fb : Option Expr} {a pa : Ann} {f : Expr}
      (ho : OccR P A d Γ ns ops oe ow (.given l fb) a) (hp : (f, pa) ∈ fb.toList.zip a.parts) :
      OccR P A d Γ ns ops oe ow f pa

theorem OccR.toOcc {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : Occ P A d Γ ns e a := by
  induction h with
  | member hD hm => exact Occ.member hD hm
  | size hD ht hr => exact Occ.size hD ht hr
  | sizeOf hD ht hr => exact Occ.sizeOf hD ht hr
  | part _ hp hn hg ih => exact Occ.part ih hp hn hg
  | operand _ hb hp ih => exact Occ.operand ih hb hp
  | body _ hb hp hT hty _ ih => exact Occ.body ih hb hp hT hty
  | fallback _ hp ih => exact Occ.fallback ih hp

/-- The operators of the scope are as many as its binders, and the ranks of their operands. -/
theorem OccR.lengths {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : ops.length = ns.length ∧ oe.length = ns.length := by
  induction h with
  | member => simp
  | size => simp
  | sizeOf => simp
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih => simp [ih.1, ih.2]
  | fallback _ _ ih => exact ih

/-- A part of a ranked expression that has no body and is no `given` is ranked, below it, in the
same scope with the same operands. -/
theorem Ranked.part_same {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e p : Expr} {a pa : Ann} (h : Ranked P A Γ ops e a) (hp : (p, pa) ∈ e.parts.zip a.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) : Ranked P A Γ ops p pa := by
  have hidx : ∃ i : Nat, e.parts[i]? = some p ∧ a.parts[i]? = some pa := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hi
    exact ⟨i, hi⟩
  obtain ⟨i, h1, h2⟩ := hidx
  cases h with
  | plain hpl hl hb hr => exact hr _ hp
  | name hp' hb => simp [hp'] at h2
  | binder hp' h => simp [hp'] at h2
  | project hp' hb hr hd =>
    rw [hp'] at h2
    simp only [Expr.parts] at h1
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact hr
    | succ i => simp at h1
  | apply hl hb hr hk =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨arg, harg, rfl⟩ := h1
    exact hr (arg, pa) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨harg, h2⟩⟩)
  | unit hl hb hr hss ht hu =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨f, hf, rfl⟩ := h1
    exact hr (f, pa) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hf, h2⟩⟩)
  | given hT hl hfb hfr => exact absurd trivial hg
  | body ho => simp [ho] at hn
  | keyed hx hp' hb hr hT hs hk =>
    rw [hp'] at h2
    rcases hx with rfl | rfl <;>
    · simp only [Expr.parts] at h1
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2; exact hr
      | succ i => simp at h1

/-- The list operand of a ranked list operator is ranked in the same scope. -/
theorem Ranked.operand {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e l b : Expr} {a al ab : Ann} (h : Ranked P A Γ ops e a) (hb : e.bodyOp? = some (l, b))
    (hp : a.parts = [al, ab]) : Ranked P A Γ ops l al := by
  cases h with
  | plain hpl => cases e <;> simp_all [Expr.bodyOp?, Expr.Plain]
  | name => simp [Expr.bodyOp?] at hb
  | binder => simp [Expr.bodyOp?] at hb
  | project => simp [Expr.bodyOp?] at hb
  | apply => simp [Expr.bodyOp?] at hb
  | unit => simp [Expr.bodyOp?] at hb
  | given => simp [Expr.bodyOp?] at hb
  | keyed hx => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb
  | body ho hp' hbl hbb hl hT hty hb' =>
    rw [hb] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [hp] at hp'
    simp only [List.cons.injEq, and_true] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    exact hl

/-- The fallback of a ranked `given` is ranked in the same scope. -/
theorem Ranked.fallback {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {l : Nat} {fb : Option Expr} {a pa : Ann} {f : Expr} (h : Ranked P A Γ ops (.given l fb) a)
    (hp : (f, pa) ∈ fb.toList.zip a.parts) : Ranked P A Γ ops f pa := by
  cases h with
  | plain hpl => exact absurd hpl (by simp [Expr.Plain])
  | given hT hl hfb hfr => exact hfr _ hp
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- An occurrence in a ranked program is ranked, with the operands of its operators. -/
theorem OccR.ranked {P : Program} {A : Annotations} (hR : RankedProgram P A) {d : Nat} {Γ : Scope}
    {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : Ranked P A Γ ops e a := by
  induction h with
  | member hD hm =>
    exact (hR _ _ hD).1 _ (Definition.mem_roots.mpr (Or.inl ⟨_, hm, rfl⟩))
  | size hD ht hr =>
    exact (hR _ _ hD).1 _ (Definition.mem_roots.mpr (Or.inr ⟨_, ht, _, hr, rfl⟩))
  | sizeOf hD ht hr =>
    exact Ranked.plain (by simp [Expr.Plain]) (by simp [Expr.parts, Ann.parts])
      (by simp [Expr.parts, Ann.parts]) (by simp [Expr.parts, Ann.parts])
  | part _ hp hn hg ih => exact ih.part_same hp hn hg
  | operand _ hb hp ih => exact ih.operand hb hp
  | body _ _ _ _ _ hrb _ => exact hrb
  | fallback _ hp ih => exact ih.fallback hp

/-- The evidence of a ranked expression has the shape of its parts. -/
theorem Ranked.length_eq {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {a : Ann} (h : Ranked P A Γ ops e a) : a.parts.length = e.parts.length := by
  cases h with
  | plain hpl hl => exact hl
  | name hp => simp [hp, Expr.parts]
  | binder hp => simp [hp, Expr.parts]
  | project hp => simp [hp, Expr.parts]
  | apply hl => simpa [Expr.parts] using hl
  | unit hl => simpa [Expr.parts] using hl
  | given hT hl => simpa [Expr.parts] using hl
  | body ho hp => rw [hp, Expr.parts_of_bodyOp ho]; rfl
  | keyed hx hp =>
    rcases hx with rfl | rfl <;> simp [hp, Expr.parts]

/-- The body of a ranked list operator, with its binder of the type of an element. -/
theorem Ranked.body_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e l b : Expr} {a al ab : Ann} (h : Ranked P A Γ ops e a) (hb : e.bodyOp? = some (l, b))
    (hp : a.parts = [al, ab]) : al.Below a ∧ ab.Below a ∧ ∃ (E : Elem) (T₀ : Ty), Typed P Γ l (.list E) ∧
      Typed P (Γ.push (.elem E)) b T₀ ∧ Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab := by
  cases h with
  | plain hpl => cases e <;> simp_all [Expr.bodyOp?, Expr.Plain]
  | name => simp [Expr.bodyOp?] at hb
  | binder => simp [Expr.bodyOp?] at hb
  | project => simp [Expr.bodyOp?] at hb
  | apply => simp [Expr.bodyOp?] at hb
  | unit => simp [Expr.bodyOp?] at hb
  | given => simp [Expr.bodyOp?] at hb
  | keyed hx => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb
  | body ho hp' hbl hbb hl hT hty hb' =>
    rw [hb] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [hp] at hp'
    simp only [List.cons.injEq, and_true] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    exact ⟨hbl, hbb, _, _, hT, hty, hb'⟩

/-- Every part of a ranked expression has evidence, below that of the expression. -/
theorem Ranked.exists_part {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {a : Ann} (h : Ranked P A Γ ops e a) {p : Expr} (hp : p ∈ e.parts) :
    ∃ pa, (p, pa) ∈ e.parts.zip a.parts ∧ pa.Below a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hl := h.length_eq
  have hi' : i < a.parts.length := by omega
  have hmem : (e.parts[i], a.parts[i]) ∈ e.parts.zip a.parts :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'⟩⟩
  exact ⟨a.parts[i], hmem, (h.part (i := i) (List.getElem?_eq_getElem hi)
    (List.getElem?_eq_getElem hi')).1⟩

/-- The scope of an occurrence is that of its definition. -/
theorem OccR.definition {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : Γ.definition = d := by
  induction h with
  | member => rfl
  | size => rfl
  | sizeOf => rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih => exact ih
  | fallback _ _ ih => exact ih

/-- What a name reads in the same instance is below it. -/
theorem Ranked.name_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {l : Nat} {a : Ann} (h : Ranked P A Γ ops (.name l) a) :
    Ann.Below (A.member Γ.definition l) a := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | name hp hb => exact hb
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- The nearest operator of an occurrence is an occurrence one scope out, and the operand of its
evidence has the rank and the layer that the occurrence has first among its operands. -/
theorem OccR.nearest {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) {op : Expr} {oe' : List Expr} (hoe : oe = op :: oe') :
    ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr),
      OccR P A d Γ' ns' ops' oe' ow op a_op ∧ op.bodyOp? = some (l, b) ∧
      a_op.parts = [al, ab] ∧ ops = (al.rank, al.layer) :: ops' := by
  induction h generalizing oe' op with
  | member => simp at hoe
  | size => simp at hoe
  | sizeOf => simp at hoe
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ _ ih => exact ih hoe
  | body ho hb hp _ _ _ _ =>
    simp only [List.cons.injEq] at hoe
    obtain ⟨rfl, rfl⟩ := hoe
    exact ⟨_, _, _, _, _, _, _, _, ho, hb, hp, rfl⟩
  | fallback _ _ ih => exact ih hoe

/-- The `k`-th operator of an occurrence is an occurrence in the scope outside it, with the rank and
layer of its operand at the `k`-th place of the operands. -/
theorem OccR.operatorAt {P : Program} {A : Annotations} :
    ∀ (k : Nat) {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann} (_ : OccR P A d Γ ns ops oe ow e a) {op : Expr},
      oe[k]? = some op →
      ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr),
        OccR P A d Γ' ns' ops' (oe.drop (k + 1)) ow op a_op ∧ op.bodyOp? = some (l, b) ∧
        a_op.parts = [al, ab] ∧ ops[k]? = some (al.rank, al.layer)
  | 0, _, _, _, _, oe, _, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨Γ', ns', ops', a_op, al, ab, l, b, h1, h2, h3, h4⟩ := h.nearest rfl
      exact ⟨Γ', ns', ops', a_op, al, ab, l, b, h1, h2, h3, by simp [h4]⟩
  | k + 1, _, _, _, _, oe, _, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨Γ', ns', ops', a_op, al, ab, l, b, h1, h2, h3, h4⟩ := h.nearest rfl
      obtain ⟨Γ'', ns'', ops'', a_op', al', ab', l', b', g1, g2, g3, g4⟩ := OccR.operatorAt k h1 hk
      exact ⟨Γ'', ns'', ops'', a_op', al', ab', l', b', g1, g2, g3, by simp [h4, g4]⟩

/-- A binder is not below its list operand. -/
theorem Ranked.binder_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {k : Nat} {a : Ann} (h : Ranked P A Γ ops (.binder k) a) {r : Nat × Nat}
    (hr : ops[k]? = some r) : ¬ (a.rank < r.1 ∨ (a.rank = r.1 ∧ a.layer < r.2)) := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | binder hp h => exact h r hr
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- What a projection reads is of a lower rank, or in a row of a rank that is not higher. -/
theorem Ranked.project_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {l : Nat} {s : Finset Nat} {T : Ty} {a : Ann}
    (h : Ranked P A Γ ops (.project e l s T) a) :
    ∀ d ∈ s, (A.member d l).rank < a.rank ∨
      (Typed P Γ e (.elem (.row d)) ∧ (A.member d l).rank ≤ a.rank) := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | project hp hb hr hd => exact hd
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- The fallback of a ranked `given` has a lower rank. -/
theorem Ranked.given_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {l : Nat} {fb : Option Expr} {a : Ann} (h : Ranked P A Γ ops (.given l fb) a) :
    a.parts.length = fb.toList.length ∧ ∀ p ∈ fb.toList.zip a.parts, p.2.rank < a.rank := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | given hT hl hfb hfr => exact ⟨hl, hfb⟩
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- The keys read by `unique` and `index` have a lower rank. -/
theorem Ranked.keyed_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e x : Expr} {a : Ann} (h : Ranked P A Γ ops e a) (hx : e = .unique x ∨ e = .index x) :
    ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s ∧
      ∀ d ∈ s, ∀ D, P.definitions[d]? = some D → ∀ k ∈ D.key, (A.member d k).rank < a.rank := by
  cases h with
  | plain hpl => rcases hx with rfl | rfl <;> simp [Expr.Plain] at hpl
  | name => rcases hx with h | h <;> simp at h
  | binder => rcases hx with h | h <;> simp at h
  | project => rcases hx with h | h <;> simp at h
  | apply => rcases hx with h | h <;> simp at h
  | unit => rcases hx with h | h <;> simp at h
  | given => rcases hx with h | h <;> simp at h
  | body ho => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at ho
  | @keyed _ _ _ x' E s _ _ hx' hp hb hr hT hs hk =>
    have hxx : x' = x := by
      rcases hx with h | h <;> rcases hx' with h' | h' <;> rw [h] at h' <;> simp at h' <;> exact h'.symm
    subst hxx
    exact ⟨E, s, hT, hs, hk⟩

/-- A unit has a higher rank than the units it reads. -/
theorem Ranked.unit_inv {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {fs : List (Expr × Nat × Nat × Int)} {a : Ann} (h : Ranked P A Γ ops (.unit fs) a) :
    ∃ ss : List (Finset Nat), ss.length = fs.length ∧
      (∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ∧
      ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, A.unitRank d p.1.2.1 p.1.2.2.1 < a.rank := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | unit hl hb hr hss ht hu => exact ⟨_, hss, ht, hu⟩
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => simp at hx

/-- An occurrence in no list operator is in the scope of its definition with no binders. -/
theorem OccR.root_scope {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) (hoe : oe = []) : Γ.binders = [] ∧ ns = [] := by
  induction h with
  | member => exact ⟨rfl, rfl⟩
  | size => exact ⟨rfl, rfl⟩
  | sizeOf => exact ⟨rfl, rfl⟩
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ _ ih => exact ih hoe
  | body => simp at hoe
  | fallback _ _ ih => exact ih hoe

/-- The nearest operator of an occurrence is an occurrence one scope out, and the scope of the
occurrence has a binder of the type of an element of its operand. -/
theorem OccR.nearest' {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) {op : Expr} {oe' : List Expr} (hoe : oe = op :: oe') :
    ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a_op al ab : Ann) (l b : Expr)
      (E : Elem), OccR P A d Γ' ns' ops' oe' ow op a_op ∧ op.bodyOp? = some (l, b) ∧
      a_op.parts = [al, ab] ∧ ops = (al.rank, al.layer) :: ops' ∧ Γ = Γ'.push (.elem E) ∧
      ns = 0 :: ns' ∧ Typed P Γ' l (.list E) := by
  induction h generalizing oe' op with
  | member => simp at hoe
  | size => simp at hoe
  | sizeOf => simp at hoe
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ _ ih => exact ih hoe
  | body ho hb hp hT _ _ _ =>
    simp only [List.cons.injEq] at hoe
    obtain ⟨rfl, rfl⟩ := hoe
    exact ⟨_, _, _, _, _, _, _, _, _, ho, hb, hp, rfl, rfl, rfl, hT⟩
  | fallback _ _ ih => exact ih hoe

end Lemma.Ir
