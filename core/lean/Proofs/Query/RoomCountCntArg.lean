module
public import Proofs.Query.RoomCountCntMc
public import Proofs.Query.RoomCountKeys

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 13: **the counts of the arguments**
(`argSound`) and **the counts of every occurrence** (`cnt_sound`).

`occE` lists every occurrence of a root with the environment of its counts: the operands of the
enclosing list operators pushed (`occE_sub`, `occE_part`, `occE_operand`, `occE_body`). An
occurrence tied to a frame (`OccR`) has an entry of `occE` whose environment bounds what it reads
(`occE_chain`): the operands of its operators by `cnt_struct` at each operand, the rest by the
environment of the root. An argument of a good instance comes from an application in the frame of
the argument (`LegitA`), so `argCnt` bounds it (`argSound`): the members and operands it reads are
of a lower rank than the member it binds, and it holds no `given` (`Inner`). Then the member counts
(`member_ok`) and the counts of every occurrence in its root environment (`cnt_sound`) bound their
places. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The entries of `occE` -/

theorem sizeOf_part_lt {e p : Expr} {a : Ann} {pa : Ann} (hp : (p, pa) ∈ e.parts.zip a.parts) :
    SizeOf.sizeOf p < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip hp).1

/-- The children of an entry of `occE`, with their environments. -/
noncomputable def kidsE (P : Program) (A : Annotations) (N : Nat) (E : Env) (e : Expr) (a : Ann) :
    List (Env × Expr × Ann) :=
  match e.bodyOp? with
  | some _ =>
    match e.parts, a.parts with
    | [l, body], [al, ab] => [(E, l, al), (E.push (cnt P A N E l al), body, ab)]
    | ps, xs => (ps.zip xs).map fun p => (E, p.1, p.2)
  | none => (e.parts.zip a.parts).map fun p => (E, p.1, p.2)

theorem occEF_succ (P : Program) (A : Annotations) (N k : Nat) (E : Env) (e : Expr) (a : Ann) :
    occEF P A N (k + 1) E e a =
      (E, e, a) :: (kidsE P A N E e a).flatMap fun c => occEF P A N k c.1 c.2.1 c.2.2 := by
  cases hb : e.bodyOp? with
  | none => simp [occEF, kidsE, hb, List.flatMap_map]
  | some lb =>
    obtain ⟨l, b⟩ := lb
    have hpe := Expr.parts_of_bodyOp hb
    rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨x, r⟩⟩⟩ <;>
      simp [occEF, kidsE, hb, hpe, ha]

theorem kidsE_part {P : Program} {A : Annotations} {N : Nat} {E : Env} {e : Expr} {a : Ann}
    {c : Env × Expr × Ann} (h : c ∈ kidsE P A N E e a) : (c.2.1, c.2.2) ∈ e.parts.zip a.parts := by
  cases hb : e.bodyOp? with
  | none =>
    simp only [kidsE, hb, List.mem_map] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact hp
  | some lb =>
    obtain ⟨l, b⟩ := lb
    have hpe := Expr.parts_of_bodyOp hb
    rw [hpe]
    rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨x, r⟩⟩⟩ <;>
      simp only [kidsE, hb, hpe, ha, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left] at h ⊢
    · obtain ⟨p, hp, rfl⟩ := h
      exact absurd hp (by simp)
    · obtain ⟨p, hp, rfl⟩ := h
      simpa using hp
    · rcases h with rfl | rfl <;> simp
    · obtain ⟨p, hp, rfl⟩ := h
      simpa using hp

theorem kidsE_size {P : Program} {A : Annotations} {N : Nat} {E : Env} {e : Expr} {a : Ann}
    {c : Env × Expr × Ann} (h : c ∈ kidsE P A N E e a) : SizeOf.sizeOf c.2.1 < SizeOf.sizeOf e :=
  sizeOf_part_lt (kidsE_part h)

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The occurrences do not depend on the fuel beyond the size. -/
theorem occEF_eq (P : Program) (A : Annotations) (N : Nat) :
    ∀ (k k' : Nat) (E : Env) (e : Expr) (a : Ann), SizeOf.sizeOf e < k → SizeOf.sizeOf e < k' →
      occEF P A N k E e a = occEF P A N k' E e a := by
  intro k
  induction k with
  | zero => intro k' E e a h; omega
  | succ k ih =>
    intro k' E e a hk hk'
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [occEF_succ, occEF_succ]
    congr 1
    exact flatMap_congr' fun c hc => by
      have := kidsE_size hc
      exact ih k'' _ _ _ (by omega) (by omega)

theorem occE_eq (P : Program) (A : Annotations) (N : Nat) {k : Nat} {E : Env} {e : Expr} {a : Ann}
    (hk : SizeOf.sizeOf e < k) : occEF P A N k E e a = occE P A N E e a :=
  occEF_eq P A N k _ E e a hk (Nat.lt_succ_self _)

theorem occE_self (P : Program) (A : Annotations) (N : Nat) (E : Env) (e : Expr) (a : Ann) :
    (E, e, a) ∈ occE P A N E e a := by
  simp only [occE, occEF]
  exact List.mem_cons_self

/-- **The occurrences below an entry are entries.** -/
theorem occE_sub (P : Program) (A : Annotations) (N : Nat) :
    ∀ (k : Nat) (E : Env) (e : Expr) (a : Ann) (x : Env × Expr × Ann), SizeOf.sizeOf e < k →
      x ∈ occEF P A N k E e a → ∀ y ∈ occE P A N x.1 x.2.1 x.2.2, y ∈ occEF P A N k E e a := by
  intro k
  induction k with
  | zero => intro E e a x h; omega
  | succ k ih =>
    intro E e a x hk hx y hy
    rw [occEF_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [occE_eq P A N hk]
      exact hy
    · rw [occEF_succ]
      refine List.mem_cons_of_mem _ ?_
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      have := kidsE_size hc
      exact List.mem_flatMap.mpr ⟨c, hc, ih c.1 c.2.1 c.2.2 x (by omega) hxc y hy⟩

theorem occE_trans (P : Program) (A : Annotations) (N : Nat) {E : Env} {e : Expr} {a : Ann}
    {x : Env × Expr × Ann} (hx : x ∈ occE P A N E e a) {y : Env × Expr × Ann}
    (hy : y ∈ occE P A N x.1 x.2.1 x.2.2) : y ∈ occE P A N E e a :=
  occE_sub P A N _ E e a x (Nat.lt_succ_self _) hx y hy

/-- A child of an entry is an entry. -/
theorem occE_kid (P : Program) (A : Annotations) (N : Nat) {E : Env} {e : Expr} {a : Ann}
    {c : Env × Expr × Ann} (hc : c ∈ kidsE P A N E e a) : c ∈ occE P A N E e a := by
  have hs := kidsE_size hc
  obtain ⟨k, hk⟩ : ∃ k, SizeOf.sizeOf e = k + 1 := ⟨SizeOf.sizeOf e - 1, by omega⟩
  simp only [occE]
  rw [occEF_succ]
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
  rw [hk, occEF_succ]
  exact List.mem_cons_self

/-- A part of an occurrence that is no list operator. -/
theorem occE_part (P : Program) (A : Annotations) (N : Nat) {E : Env} {e p : Expr} {a pa : Ann}
    (hn : e.bodyOp? = none) (hp : (p, pa) ∈ e.parts.zip a.parts) :
    (E, p, pa) ∈ occE P A N E e a :=
  occE_kid P A N (by simp only [kidsE, hn]; exact List.mem_map.mpr ⟨(p, pa), hp, rfl⟩)

/-- The operand and the body of a list operator, the body with the operand's count pushed. -/
theorem occE_operand_body (P : Program) (A : Annotations) (N : Nat) {E : Env} {e l b : Expr}
    {a al ab : Ann} (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab]) :
    (E, l, al) ∈ occE P A N E e a ∧ (E.push (cnt P A N E l al), b, ab) ∈ occE P A N E e a := by
  have hpe := Expr.parts_of_bodyOp hb
  have hk : kidsE P A N E e a = [(E, l, al), (E.push (cnt P A N E l al), b, ab)] := by
    simp [kidsE, hb, hpe, hp]
  exact ⟨occE_kid P A N (by rw [hk]; simp), occE_kid P A N (by rw [hk]; simp)⟩

/-! ## Frames one binder out -/

theorem holdF_tail {C : Check} {i : Instance} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} (h : HoldF C (.mk i (x :: bs) ow)) :
    HoldF C (.mk i bs ow) := by
  refine HoldF.mk h.instance' (fun b hb => h.bound b (List.mem_cons_of_mem _ hb)) ?_
  intro k b hk
  have := h.binds (k + 1) b (by simpa [Frame.bound] using hk)
  have e : outside (Frame.mk i (x :: bs) ow).instance (Frame.mk i (x :: bs) ow).bound
      (Frame.mk i (x :: bs) ow).owner (k + 1) = outside i bs ow k := rfl
  rw [e] at this
  exact this

theorem goodF_cons {i : Instance} {ow : Option Nat} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : GoodF w A (.mk i (x :: bs) ow)) :
    GoodF w A (.mk i bs ow) := by
  cases h with
  | mk hi hb =>
    refine GoodF.mk hi fun k t j op hk => ?_
    have h' := hb (k + 1) t j op (by simpa using hk)
    cases h' with
    | zero hb' hg => exact GoodB.zero hb' hg
    | pos hb' hj ht => exact GoodB.pos hb' hj ht

theorem frameW_tail {P : Program} {i : Instance} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {Γ : Scope} {T : Ty} {n : Nat}
    {ns : List Nat} (h : FrameTyW P A (.mk i (x :: bs) ow) (Γ.push T) (n :: ns)) :
    FrameTyW P A (.mk i bs ow) Γ ns := by
  have := QueryDepthW.Rank.frameW_drop h 1
  simpa [Frame.instance, Frame.bound, Frame.owner, Scope.push] using this

/-! ## The chain of environments -/

/-- The actual enclosing binders and the operand counts pushed along a path in
`occE`. Typing and occurrence evidence depend only on the program, including
when the application captures a frame from another world. -/
inductive OperandEnv (P : Program) (A : Annotations) (N : Nat) (E0 : Nat → Env) :
    Env → Frame → List (Nat × Nat) → Prop where
  | root {i : Instance} {ow : Option Nat}
      (ty : FrameTyW P A (.mk i [] ow) ⟨i.definition, []⟩ []) :
      OperandEnv P A N E0 (E0 i.definition) (.mk i [] ow) []
  | push {E : Env} {Φ : Frame} {os : List (Nat × Nat)} {Γ : Scope} {ns : List Nat}
      {op l b : Expr} {a al ab : Ann} (parent : OperandEnv P A N E0 E Φ os)
      (occ : OccR P A Φ.instance.definition Γ ns os Φ.operators Φ.owner op a)
      (ty : FrameTyW P A Φ Γ ns) (body : op.bodyOp? = some (l, b)) (parts : a.parts = [al, ab])
      (t : Thunk) (pos : Nat) : OperandEnv P A N E0 (E.push (cnt P A N E l al))
        (Φ.extend op t pos) ((al.rank, al.layer) :: os)

/-- Locate the counted occurrence and all its operand slots before evaluating
any of the expressions in the captured frame. -/
theorem occE_chain_at {P : Program} (N : Nat) (E0 : Nat → Env) :
    ∀ {d : Nat} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann}, OccR P A d Γ ns os oe ow e a →
      ¬ e.IsSizeOf → ∀ Φ : Frame, Φ.instance.definition = d → Φ.operators = oe → Φ.owner = ow →
      FrameTyW P A Φ Γ ns →
      ∃ (D : Definition) (r : Expr × Ann) (E : Env), P.definitions[d]? = some D ∧
        r ∈ D.roots A d ∧ (E, e, a) ∈ occE P A N (E0 d) r.1 r.2 ∧
        OperandEnv P A N E0 E Φ os := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  intro d Γ ns os oe ow e a h
  induction h with
  | @member D m hD hm =>
    intro _ Φ hd hoe how hF
    have hb : Φ.bound = [] := by
      simpa [Frame.operators] using hoe
    exact ⟨D, (m.expr, A.member d m.label), E0 d, hD,
      Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩), occE_self _ _ _ _ _ _,
      by cases Φ with | mk i bs ow => cases hb; subst d; exact OperandEnv.root hF⟩
  | @size D t r hD ht hr =>
    intro _ Φ hd hoe how hF
    have hb : Φ.bound = [] := by
      simpa [Frame.operators] using hoe
    exact ⟨D, (r.size, A.size d t.measure r.name), E0 d, hD,
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩), occE_self _ _ _ _ _ _,
      by cases Φ with | mk i bs ow => cases hb; subst d; exact OperandEnv.root hF⟩
  | sizeOf => intro hs; exact absurd trivial hs
  | @part Γ ns os oe ow e p a pa ho hp hn hg ih =>
    intro _ Φ hd hoe how hF
    obtain ⟨D, r, E, hD, hr, hE, hok⟩ := ih (hne (List.of_mem_zip hp).1) Φ hd hoe how hF
    exact ⟨D, r, E, hD, hr, occE_trans _ _ _ hE (occE_part _ _ _ hn hp), hok⟩
  | @operand Γ ns os oe ow e l b a al ab ho hb hp ih =>
    intro _ Φ hd hoe how hF
    have hl : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
    obtain ⟨D, r, E, hD, hr, hE, hok⟩ := ih (hne hl) Φ hd hoe how hF
    exact ⟨D, r, E, hD, hr, occE_trans _ _ _ hE (occE_operand_body _ _ _ hb hp).1, hok⟩
  | @body Γ ns os oe ow e l b a al ab El ho hb hp hT T₀ hty hrb ih =>
    intro _ Φ hd hoe how hF
    obtain ⟨i, bs, ow'⟩ := Φ
    change i.definition = d at hd
    change ow' = ow at how
    cases bs with
    | nil => simp [Frame.operators, Frame.bound] at hoe
    | cons x bs =>
      obtain ⟨⟨t, pos⟩, op⟩ := x
      simp only [Frame.operators, Frame.bound, List.map_cons, List.cons.injEq] at hoe
      obtain ⟨hop, hoe'⟩ := hoe
      subst op
      have hl : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
      have hF' := frameW_tail hF
      obtain ⟨D, r, E, hD, hr, hE, hok⟩ := ih (hne hl) (.mk i bs ow') hd
        (by simpa [Frame.operators, Frame.bound] using hoe') how hF'
      refine ⟨D, r, _, hD, hr, occE_trans _ _ _ hE (occE_operand_body _ _ _ hb hp).2, ?_⟩
      exact OperandEnv.push hok (Γ := Γ) (ns := ns) (by
        simpa [Frame.operators, Frame.bound, Frame.owner, Frame.instance, hd, hoe', how] using ho)
        hF' hb hp t pos
  | @fallback Γ ns os oe ow l fb a pa f ho hp ih =>
    intro _ Φ hd hoe how hF
    obtain ⟨D, r, E, hD, hr, hE, hok⟩ := ih (by simp [Expr.IsSizeOf]) Φ hd hoe how hF
    have hp' : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    exact ⟨D, r, E, hD, hr, occE_trans _ _ _ hE (occE_part _ _ _ rfl hp'), hok⟩

/-- Numeric soundness of the recovered environment when its frame is legit in
the counting world. Other callers can use its path independently. -/
theorem OperandEnv.envOK (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    (E0 : Nat → Env) (Ok : Ann → Prop) (hOk : ∀ a X, NotAbove a X → Ok X → Ok a) (ga : Prop)
    (h0 : ∀ (d : Nat) (Φ : Frame), Φ.instance.definition = d → Φ.bound = [] → GoodF w A Φ →
      HoldF (LegitA w A) Φ → FrameTyW w.ctx.prog A Φ ⟨d, []⟩ [] →
      ∀ X, Ok X → EnvOK w A (E0 d) Φ [] X ga)
    {E : Env} {Φ : Frame} {os : List (Nat × Nat)} (path : OperandEnv w.ctx.prog A N E0 E Φ os)
    (hG : GoodF w A Φ) (hH : HoldF (LegitA w A) Φ) : ∀ X, Ok X → EnvOK w A E Φ os X ga := by
  induction path with
  | root ty => exact h0 _ _ rfl rfl hG hH ty
  | @push E Φ os Γ ns op l b a al ab parent occ ty hb hp t pos ih =>
    cases Φ with
    | mk i bs ow =>
      have good := goodF_cons hG
      have legit := holdF_tail hH
      have env := ih good legit
      intro X hX
      refine envOK_push (env X hX) hb (r₀ := (al.rank, al.layer)) (fun hg => ?_) t pos
      have hal : Ok al := hOk al X (by unfold NotAboveP at hg; unfold NotAbove; omega) hX
      have site : Site w A (.mk i bs ow) os l al :=
        ⟨⟨Γ, ns, OccR.operand occ hb hp, ty⟩, good, legit⟩
      exact cnt_struct F N hN _ l al E _ os al ga (Nat.lt_succ_self _) site (notAbove_refl _)
        (env al hal) (Or.inr (occR_part_inner occ (by rw [Expr.parts_of_bodyOp hb, hp]; simp)))

/-- **An occurrence tied to a frame has an entry of `occE` whose environment bounds what it
reads**, for every ceiling `X` of the kind `Ok` (closed downwards), when the environment of the root
does. -/
theorem occE_chain (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    (E0 : Nat → Env) (Ok : Ann → Prop) (hOk : ∀ a X, NotAbove a X → Ok X → Ok a) (ga : Prop)
    (h0 : ∀ (d : Nat) (Φ : Frame), Φ.instance.definition = d → Φ.bound = [] → GoodF w A Φ →
      HoldF (LegitA w A) Φ → FrameTyW w.ctx.prog A Φ ⟨d, []⟩ [] →
      ∀ X, Ok X → EnvOK w A (E0 d) Φ [] X ga) :
    ∀ {d : Nat} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann}, OccR w.ctx.prog A d Γ ns os oe ow e a →
      ¬ e.IsSizeOf → ∀ Φ : Frame, Φ.instance.definition = d → Φ.operators = oe → Φ.owner = ow →
      FrameTyW w.ctx.prog A Φ Γ ns → GoodF w A Φ → HoldF (LegitA w A) Φ →
      ∃ (D : Definition) (r : Expr × Ann) (E : Env), w.ctx.prog.definitions[d]? = some D ∧
        r ∈ D.roots A d ∧ (E, e, a) ∈ occE w.ctx.prog A N (E0 d) r.1 r.2 ∧
        ∀ X, Ok X → EnvOK w A E Φ os X ga := by
  intro d Γ ns os oe ow e a h hs Φ hd hoe how hF hG hH
  obtain ⟨D, r, E, hD, hr, hE, path⟩ := occE_chain_at N E0 h hs Φ hd hoe how hF
  exact ⟨D, r, E, hD, hr, hE, path.envOK F N hN E0 Ok hOk ga h0 hG hH⟩

/-! ## The counts of the arguments -/

theorem Cnt.Le.refl (x : Cnt) : Cnt.Le x x := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem Cnt.Le.trans {x y z : Cnt} (h : Cnt.Le x y) (h' : Cnt.Le y z) : Cnt.Le x z :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.1.trans h'.2.2.2.2.1, h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

theorem le_supL {c : Cnt} : ∀ {xs : List Cnt}, c ∈ xs → Cnt.Le c (Cnt.supL xs)
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    simp only [Cnt.supL, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Cnt.Le, Cnt.sup]
      exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
        le_max_left _ _⟩
    · have := le_supL h
      simp only [Cnt.supL] at this
      simp only [Cnt.Le, Cnt.sup] at this ⊢
      exact ⟨this.1.trans (le_max_right _ _), this.2.1.trans (le_max_right _ _),
        this.2.2.1.trans (le_max_right _ _), this.2.2.2.1.trans (le_max_right _ _),
        this.2.2.2.2.1.trans (le_max_right _ _), this.2.2.2.2.2.trans (le_max_right _ _)⟩

theorem le_supL_map {α : Type} {f : α → Cnt} {xs : List α} {x : α} (h : x ∈ xs) :
    Cnt.Le (f x) (Cnt.supL (xs.map f)) :=
  le_supL (List.mem_map.mpr ⟨x, h, rfl⟩)

/-- **`argCnt` bounds the count of every argument of an application of `d` in its environment.** -/
theorem le_argCnt {P : Program} {N : Nat} {M : Nat → Nat → Cnt} {d l dd : Nat} {D : Definition}
    (hD : P.definitions[dd]? = some D) {r : Expr × Ann} (hr : r ∈ D.roots A dd) {E : Env}
    {n : Nat} {args : List (Nat × Expr)} {a : Ann}
    (ho : (E, Expr.apply d n args, a) ∈
      occE P A N ({ d := dd, ops := [], low := M, row := M, arg := M } : Env) r.1 r.2)
    {x : Expr} {xa : Ann} (hx : ((l, x), xa) ∈ args.zip a.parts) :
    Cnt.Le (cnt P A N E x xa) (argCnt P A N M d l) := by
  unfold argCnt
  refine Cnt.Le.trans ?_ (le_supL_map (show (D, dd) ∈ P.definitions.zipIdx from List.mem_zipIdx_iff_getElem?.mpr hD))
  refine Cnt.Le.trans ?_ (le_supL_map hr)
  refine Cnt.Le.trans ?_ (le_supL_map ho)
  simp only [↓reduceIte]
  refine Cnt.Le.trans (Cnt.Le.refl _) (le_supL_map (f := fun x => cnt P A N E x.1.2 x.2)
    (List.mem_filter.mpr ⟨hx, by simp⟩))

theorem exists_zip_of_mem {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length)
    {x : α} (h : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨ys[i]'(hl ▸ hi), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

theorem Ranked.apply_rank {P : Program} {Γ : Scope} {ops : List (Nat × Nat)} {f n : Nat}
    {args : List (Nat × Expr)} {a : Ann} (h : Ranked P A Γ ops (.apply f n args) a) :
    ∀ p ∈ args.zip a.parts, p.2.rank < (A.member f p.1.1).rank := by
  cases h with
  | plain hpl => simp [Expr.Plain] at hpl
  | apply _ _ _ hk => exact hk
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => rcases hx with h | h <;> cases h

theorem goodF_instance {Φ : Frame} (h : GoodF w A Φ) : GoodI w A Φ.instance := by
  cases h with
  | mk hi _ => exact hi

/-- The environment of a root of `argCnt` bounds what an expression below the ceiling `X` of a rank
below `R` reads, when `M` bounds the member places of a rank below `R`. -/
theorem envOK_argRoot {M : Nat → Nat → Cnt} {R : Nat} (hM : MOK w A M R) (d : Nat) (Φ : Frame)
    (hd : Φ.instance.definition = d) (hb : Φ.bound = []) (hG : GoodF w A Φ)
    (hH : HoldF (LegitA w A) Φ) (hF : FrameTyW w.ctx.prog A Φ ⟨d, []⟩ []) (X : Ann)
    (hX : X.rank < R) :
    EnvOK w A ({ d := d, ops := [], low := M, row := M, arg := M } : Env) Φ [] X False := by
  have hIT := (TS.frameW_inv hF).2.1
  refine ⟨hd.symm, fun k t pos op l b hk => by simp [hb] at hk, ?_, ?_, ?_, fun h => h.elim⟩
  · intro l D m hD hm hbel
    exact hM Φ.instance l D m (goodF_instance hG) hIT hH.instance' hD hm
      (by unfold Ann.Below at hbel; omega)
  · intro j l D m hG' hT' hH' hD hm hlt
    exact hM j l D m hG' hT' hH' hD hm (by omega)
  · intro j l D m _ hG' hT' hH' hD hm hle
    exact hM j l D m hG' hT' hH' hD hm (by omega)

/-- Locate a pending argument at its maker, with its precise operand slots and
the smaller rank of its evidence. This inclusion in `argCnt` is independent
of which world made the caller's bindings. -/
theorem argument_occurrence (F : FamWorld w A L) (N : Nat) (M : Nat → Nat → Cnt)
    {j : Instance} {l : Nat} {x : Expr} {Ψ : Frame} (maker : ArgApp w A j)
    (hx : j.argument l = some (.pending x Ψ)) :
    ∃ (E : Env) (xa : Ann) (Γ : Scope) (ns : List Nat) (os : List (Nat × Nat)),
      OperandEnv w.ctx.prog A N
        (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Ψ os ∧
      OccR w.ctx.prog A Ψ.instance.definition Γ ns os Ψ.operators Ψ.owner x xa ∧
      FrameTyW w.ctx.prog A Ψ Γ ns ∧ GoodF w A Ψ ∧
      Inner w.ctx.prog A Ψ.instance.definition x xa ∧ xa.rank < (A.member j.definition l).rank ∧
      Cnt.Le (cnt w.ctx.prog A N E x xa) (argCnt w.ctx.prog A N M j.definition l) := by
  obtain ⟨n, args, hmem, hgp⟩ := maker l x Ψ hx
  obtain ⟨⟨-, -, d', Γ, ns, os, a, hd', hocc, hF, -⟩, hGF⟩ := hgp.inv
  dsimp only at hd' hocc hF hGF
  subst hd'
  have hr := hocc.ranked F.hyp.setup.planned.haccepted.hranked
  have hlen : args.length = a.parts.length := by
    have := hr.length_eq
    simp only [Expr.parts, List.length_map] at this
    exact this.symm
  obtain ⟨xa, hzip⟩ := exists_zip_of_mem hlen hmem
  have hpx : (x, xa) ∈ (Expr.apply j.definition n args).parts.zip a.parts := by
    simp only [Expr.parts, List.zip_map_left, List.mem_map]
    exact ⟨((l, x), xa), hzip, rfl⟩
  obtain ⟨D, r, E, hD, hroot, hE, path⟩ := occE_chain_at N
    (fun d => ({ d := d, ops := [], low := M, row := M, arg := M } : Env))
    hocc (by simp [Expr.IsSizeOf]) Ψ rfl rfl rfl hF
  exact ⟨E, xa, Γ, ns, os, path, OccR.part hocc hpx rfl (by simp [Expr.IsGiven]), hF, hGF,
    occR_part_inner hocc hpx, Ranked.apply_rank hr _ hzip, le_argCnt hD hroot hE hzip⟩

/-- **The counts of the arguments bound the argument places** (`ArgSound`). -/
theorem argSound (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) : ArgSound w A N := by
  intro M R hM j l x Ψ hGI hIT hH hx hle
  obtain ⟨E, xa, Γ, ns, os, path, occ, ty, good, inner, rank, budget⟩ :=
    argument_occurrence F N M (HoldI.inst hH) hx
  have legit : HoldF (LegitA w A) Ψ := by
    cases HoldI.argument hH hx with
    | pending h => exact h
  have env := path.envOK F N hN _ (fun X => X.rank < R)
    (fun a X h hX => lt_of_le_of_lt h.rank_le hX) False
    (fun d Φ hd hb hG hH' hF X hX => envOK_argRoot hM d Φ hd hb hG hH' hF X hX)
    good legit xa (lt_of_lt_of_le rank hle)
  exact CntOK.mono (cnt_struct F N hN _ x xa E Ψ os xa False (Nat.lt_succ_self _)
    ⟨⟨Γ, ns, occ, ty⟩, good, legit⟩ (notAbove_refl _) env (Or.inr inner)) budget

/-! ## The member counts and every occurrence -/

/-- **The member counts bound the member places** of a good, well-typed, legit instance. -/
theorem member_ok (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    {j : Instance} {l : Nat} {D : Definition} {m : MemberDecl} (hGI : GoodI w A j)
    (hIT : InstTyW w.ctx.prog A j) (hH : HoldI (LegitA w A) j)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    CntOK w ⟨j.frame l, m.expr⟩ (member w.ctx.prog A N j.definition l) :=
  mc_ok F N hN hR (argSound F N hN) _ (N + 1) _ j.definition l j D m rfl rfl rfl hGI hIT hH hD hm
    (Nat.sub_le _ _)

/-- The member counts bound the member places of every rank. -/
theorem mok_member (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N) (R : Nat) :
    MOK w A (member w.ctx.prog A N) R :=
  fun _ _ _ _ hGI hIT hH hD hm _ => member_ok F N hN hR hGI hIT hH hD hm

/-- **The environment of a root bounds what every expression of the root reads.** -/
theorem envOK_root (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N) (d : Nat)
    (Φ : Frame) (hd : Φ.instance.definition = d) (hb : Φ.bound = []) (hG : GoodF w A Φ)
    (hH : HoldF (LegitA w A) Φ) (hF : FrameTyW w.ctx.prog A Φ ⟨d, []⟩ []) (X : Ann) :
    EnvOK w A (rootEnv w.ctx.prog A N d) Φ [] X True := by
  have hIT := (TS.frameW_inv hF).2.1
  have hGI := goodF_instance hG
  refine ⟨hd.symm, fun k t pos op l b hk => by simp [hb] at hk, ?_, ?_, ?_, ?_⟩
  · intro l D m hD hm _
    exact member_ok F N hN hR hGI hIT hH.instance' hD hm
  · intro j l D m hG' hT' hH' hD hm _
    exact member_ok F N hN hR hG' hT' hH' hD hm
  · intro j l D m _ hG' hT' hH' hD hm _
    exact member_ok F N hN hR hG' hT' hH' hD hm
  · intro _ l x Ψ hx _
    exact argSound F N hN _ _ (mok_member F N hN hR _) Φ.instance l x Ψ hGI hIT hH.instance' hx
      le_rfl

/-- **The counts of every occurrence bound its places** (`cnt_sound`): a place at a site has an
entry of `allOcc` whose count, in the root environment with the operands pushed, bounds it. -/
theorem cnt_sound (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann} (S : Site w A Φ os e a)
    (hs : ¬ e.IsSizeOf) :
    ∃ E, (Φ.instance.definition, E, e, a) ∈ allOcc w.ctx.prog A N ∧
      CntOK w ⟨Φ, e⟩ (cnt w.ctx.prog A N E e a) := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  obtain ⟨D, r, E, hD, hr, hE, hok⟩ := occE_chain F N hN (rootEnv w.ctx.prog A N) (fun _ => True)
    (fun _ _ _ _ => trivial) True
    (fun d Φ hd hb hG hH hF X _ => envOK_root F N hN hR d Φ hd hb hG hH hF X)
    hocc hs Φ rfl rfl rfl hF S.gf S.lg
  refine ⟨E, ?_, cnt_struct F N hN _ e a E Φ os a True (Nat.lt_succ_self _) S (notAbove_refl _)
    (hok a trivial) (Or.inl trivial)⟩
  refine List.mem_flatMap.mpr ⟨(D, Φ.instance.definition), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨(E, e, a), hE, rfl⟩⟩

/-- The request of a plan gives at most `N` rows to a key. -/
theorem hN_of_reqRowsIn {r : Key → Option ReqVal} {N : Nat} (h : RoomCount.ReqRowsIn r N) :
    ∀ (key : Key) n, r key = some (.rows n) → n ≤ N := by
  intro key n hk
  obtain ⟨ks, hks, hsum⟩ := h
  have hmem : key ∈ ks := hks key (by simp [hk])
  have := Finset.single_le_sum (f := fun k => ((r k).map ReqVal.weight).getD 0)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [hk, Option.map_some, Option.getD_some, ReqVal.weight] at this
  omega

end Lemma.Link.RoomCount.CntS
