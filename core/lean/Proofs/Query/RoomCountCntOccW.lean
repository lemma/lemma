module
public import Proofs.Query.RoomCountCntArg

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 14: **the counts of every occurrence of
`occW`**, abstract (`W`) and concrete (`C`).

`occWF` lists every occurrence of a root with two environments: `W`, the operands pushed with their
abstract counts (`cnt`), and `C`, with their concrete counts (`cntB true`). An occurrence tied to a
frame (`OccR`) has an entry of `occW` whose `W` bounds what it reads, and whose `C` does too when
every binder of the frame is bound to an element (`Concrete`): then each operand on the way is at a
concrete frame, so `cnt_structC` at `conc = true` bounds it (`occW_chain`). So the abstract count of
the entry bounds the place, and the concrete one does at a concrete frame (`cnt_soundW`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The entries of `occWF` -/

/-- The entries of `occWF` below an occurrence, with its fields as the arguments. -/
noncomputable def occO (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (k : Nat) (o : Occ) :
    List Occ :=
  occWF P A N reg k o.d o.W o.C o.abs o.prod o.F o.e o.a

/-- The children of an entry of `occWF`. -/
noncomputable def kidsW (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (o : Occ) :
    List Occ :=
  match o.e.bodyOp?, o.e.parts, o.a.parts with
  | some _, [l, body], [al, ab] =>
    let m := len al + 1
    let el := (cnt P A N o.W l al).el
    let t := o.F * el
    let Fb := if reg then o.F * m else al.total + o.F
    let xs' := (⟨o.F, t⟩ : Abs) :: o.abs.map fun x => (⟨x.a * m, x.t * m⟩ : Abs)
    [⟨o.d, o.W, o.C, l, al, o.F, o.abs, false⟩,
      ⟨o.d, o.W.push (cnt P A N o.W l al), o.C.push (cntB P A N true o.C l al), body, ab, Fb, xs',
        o.e matches .map _ _⟩]
  | _, ps, xs => (ps.zip xs).map fun p =>
      ⟨o.d, o.W, o.C, p.1, p.2, o.F, o.abs, o.e matches .list _ _⟩

theorem occO_succ (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (k : Nat) (o : Occ) :
    occO P A N reg (k + 1) o = o :: (kidsW P A N reg o).flatMap (occO P A N reg k) := by
  obtain ⟨d, W, C, e, a, F, xs, pr⟩ := o
  cases e <;> simp only [occO, kidsW, occWF, Expr.bodyOp?, Expr.parts] <;>
    rcases a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨x, r⟩⟩⟩ <;> simp [occO, List.flatMap_map]

theorem kidsW_part {P : Program} {A : Annotations} {N : Nat} {reg : Bool} {o c : Occ}
    (h : c ∈ kidsW P A N reg o) : c.d = o.d ∧ (c.e, c.a) ∈ o.e.parts.zip o.a.parts := by
  unfold kidsW at h
  split at h
  · rename_i hp ha
    rw [hp, ha]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · rename_i ps xs _
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, hp⟩

theorem kidsW_size {P : Program} {A : Annotations} {N : Nat} {reg : Bool} {o c : Occ}
    (h : c ∈ kidsW P A N reg o) : SizeOf.sizeOf c.e < SizeOf.sizeOf o.e :=
  sizeOf_part_lt (kidsW_part h).2

/-- The entries do not depend on the fuel beyond the size. -/
theorem occO_eq (P : Program) (A : Annotations) (N : Nat) (reg : Bool) :
    ∀ (k k' : Nat) (o : Occ), SizeOf.sizeOf o.e < k → SizeOf.sizeOf o.e < k' →
      occO P A N reg k o = occO P A N reg k' o := by
  intro k
  induction k with
  | zero => intro k' o h; omega
  | succ k ih =>
    intro k' o hk hk'
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [occO_succ, occO_succ]
    congr 1
    exact flatMap_congr' fun c hc => by
      have := kidsW_size hc
      exact ih k'' _ (by omega) (by omega)

theorem occO_self (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (o : Occ) :
    o ∈ occO P A N reg (SizeOf.sizeOf o.e + 1) o := by
  rw [occO_succ]
  exact List.mem_cons_self

/-- **The entries below an entry are entries.** -/
theorem occO_sub (P : Program) (A : Annotations) (N : Nat) (reg : Bool) :
    ∀ (k : Nat) (o x : Occ), SizeOf.sizeOf o.e < k → x ∈ occO P A N reg k o →
      ∀ y ∈ occO P A N reg (SizeOf.sizeOf x.e + 1) x, y ∈ occO P A N reg k o := by
  intro k
  induction k with
  | zero => intro o x h; omega
  | succ k ih =>
    intro o x hk hx y hy
    rw [occO_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [occO_eq P A N reg (k + 1) (SizeOf.sizeOf x.e + 1) x hk (Nat.lt_succ_self _)]
      exact hy
    · rw [occO_succ]
      refine List.mem_cons_of_mem _ ?_
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      have := kidsW_size hc
      exact List.mem_flatMap.mpr ⟨c, hc, ih c x (by omega) hxc y hy⟩

/-- A child of an entry is an entry. -/
theorem occO_kid (P : Program) (A : Annotations) (N : Nat) (reg : Bool) {o c : Occ}
    (hc : c ∈ kidsW P A N reg o) : c ∈ occO P A N reg (SizeOf.sizeOf o.e + 1) o := by
  rw [occO_succ]
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
  have hs := kidsW_size hc
  obtain ⟨k, hk⟩ : ∃ k, SizeOf.sizeOf o.e = k + 1 := ⟨SizeOf.sizeOf o.e - 1, by omega⟩
  rw [hk, occO_eq P A N reg (k + 1) (SizeOf.sizeOf c.e + 1) c (by omega) (Nat.lt_succ_self _)]
  exact occO_self P A N reg c

/-- A part of an occurrence that is no list operator, in the same environments. -/
theorem kidsW_part_of {P : Program} {A : Annotations} {N : Nat} {reg : Bool} {o : Occ} {p : Expr}
    {pa : Ann} (hn : o.e.bodyOp? = none) (hp : (p, pa) ∈ o.e.parts.zip o.a.parts) :
    ∃ c ∈ kidsW P A N reg o, c.d = o.d ∧ c.W = o.W ∧ c.C = o.C ∧ c.e = p ∧ c.a = pa := by
  unfold kidsW
  split
  · rename_i hb _ _
    rw [hn] at hb
    cases hb
  · exact ⟨_, List.mem_map.mpr ⟨(p, pa), hp, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The operand and the body of a list operator, the body with the counts of the operand pushed. -/
theorem kidsW_operand_body {P : Program} {A : Annotations} {N : Nat} {reg : Bool} {o : Occ}
    {l b : Expr} {al ab : Ann} (hb : o.e.bodyOp? = some (l, b)) (hp : o.a.parts = [al, ab]) :
    (∃ c ∈ kidsW P A N reg o, c.d = o.d ∧ c.W = o.W ∧ c.C = o.C ∧ c.e = l ∧ c.a = al) ∧
    ∃ c ∈ kidsW P A N reg o, c.d = o.d ∧ c.W = o.W.push (cnt P A N o.W l al) ∧
      c.C = o.C.push (cntB P A N true o.C l al) ∧ c.e = b ∧ c.a = ab := by
  have hpe := Expr.parts_of_bodyOp hb
  unfold kidsW
  split
  · rename_i hb' hp' ha'
    rw [hpe] at hp'
    rw [hp] at ha'
    simp only [List.cons.injEq, and_true] at hp' ha'
    obtain ⟨rfl, rfl⟩ := hp'
    obtain ⟨rfl, rfl⟩ := ha'
    exact ⟨⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rename_i hno
    exact (hno _ _ _ _ _ hb hpe hp).elim

/-! ## Every occurrence tied to a frame -/

/-- The root entry of `occW`. -/
noncomputable def rootO (P : Program) (A : Annotations) (N : Nat) (Fr : Nat → Nat) (d : Nat)
    (r : Expr × Ann) : Occ :=
  ⟨d, rootEnv P A N d, rootEnv P A N d, r.1, r.2, Fr d, [], false⟩

theorem concrete_tail {i : Instance} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} (h : Concrete (.mk i (x :: bs) ow)) :
    x.1.2 ≠ 0 ∧ Concrete (.mk i bs ow) :=
  ⟨h x (by simp [Frame.bound]), fun b hb => h b (by simp [Frame.bound] at hb ⊢; exact Or.inr hb)⟩

/-- **An occurrence tied to a frame has an entry of `occW` whose environments bound what it
reads**: `W` always, `C` at a concrete frame. -/
theorem occW_chain (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (reg : Bool) (Fr : Nat → Nat) :
    ∀ {d : Nat} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann}, OccR w.ctx.prog A d Γ ns os oe ow e a →
      ¬ e.IsSizeOf → ∀ Φ : Frame, Φ.instance.definition = d → Φ.operators = oe → Φ.owner = ow →
      FrameTyW w.ctx.prog A Φ Γ ns → GoodF w A Φ → HoldF (LegitA w A) Φ →
      ∃ (D : Definition) (r : Expr × Ann) (o : Occ), w.ctx.prog.definitions[d]? = some D ∧
        r ∈ D.roots A d ∧
        o ∈ occO w.ctx.prog A N reg (SizeOf.sizeOf r.1 + 1) (rootO w.ctx.prog A N Fr d r) ∧
        o.d = d ∧ o.e = e ∧ o.a = a ∧ (∀ X, EnvOK w A o.W Φ os X True) ∧
        (Concrete Φ → ∀ X, EnvOK w A o.C Φ os X True) := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  have hroot : ∀ (d : Nat) (Φ : Frame), Φ.instance.definition = d → Φ.bound = [] → GoodF w A Φ →
      HoldF (LegitA w A) Φ → FrameTyW w.ctx.prog A Φ ⟨d, []⟩ [] →
      ∀ X, EnvOK w A (rootEnv w.ctx.prog A N d) Φ [] X True :=
    fun d Φ hd hb hG hH hF X => envOK_root F N hN hR d Φ hd hb hG hH hF X
  intro d Γ ns os oe ow e a h
  induction h with
  | @member D m hD hm =>
    intro _ Φ hd hoe how hF hG hH
    have hb : Φ.bound = [] := by
      simpa [Frame.operators] using hoe
    exact ⟨D, (m.expr, A.member d m.label), _, hD,
      Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩), occO_self _ _ _ _ _, rfl, rfl, rfl,
      hroot d Φ hd hb hG hH hF, fun _ => hroot d Φ hd hb hG hH hF⟩
  | @size D t r hD ht hr =>
    intro _ Φ hd hoe how hF hG hH
    have hb : Φ.bound = [] := by
      simpa [Frame.operators] using hoe
    exact ⟨D, (r.size, A.size d t.measure r.name), _, hD,
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩), occO_self _ _ _ _ _, rfl, rfl, rfl,
      hroot d Φ hd hb hG hH hF, fun _ => hroot d Φ hd hb hG hH hF⟩
  | sizeOf => intro hs; exact absurd trivial hs
  | @part Γ ns os oe ow e p a pa ho hp hn hg ih =>
    intro _ Φ hd hoe how hF hG hH
    obtain ⟨D, r, o, hD, hr, hO, hod, hoe', hoa, hW, hC⟩ :=
      ih (hne (List.of_mem_zip hp).1) Φ hd hoe how hF hG hH
    subst hoe' hoa
    obtain ⟨c, hc, hcd, hcW, hcC, hce, hca⟩ := kidsW_part_of (P := w.ctx.prog) (A := A) (N := N)
      (reg := reg) hn hp
    refine ⟨D, r, c, hD, hr, occO_sub _ _ _ _ _ _ _ (Nat.lt_succ_self _) hO c
      (occO_kid _ _ _ _ hc), hcd.trans hod, hce, hca, ?_, ?_⟩
    · rw [hcW]; exact hW
    · rw [hcC]; exact hC
  | @operand Γ ns os oe ow e l b a al ab ho hb hp ih =>
    intro _ Φ hd hoe how hF hG hH
    have hl : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
    obtain ⟨D, r, o, hD, hr, hO, hod, hoe', hoa, hW, hC⟩ := ih (hne hl) Φ hd hoe how hF hG hH
    subst hoe' hoa
    obtain ⟨c, hc, hcd, hcW, hcC, hce, hca⟩ :=
      (kidsW_operand_body (P := w.ctx.prog) (A := A) (N := N) (reg := reg) hb hp).1
    refine ⟨D, r, c, hD, hr, occO_sub _ _ _ _ _ _ _ (Nat.lt_succ_self _) hO c
      (occO_kid _ _ _ _ hc), hcd.trans hod, hce, hca, ?_, ?_⟩
    · rw [hcW]; exact hW
    · rw [hcC]; exact hC
  | @body Γ ns os oe ow e l b a al ab El ho hb hp hT T₀ hty hrb ih =>
    intro _ Φ hd hoe how hF hG hH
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
      have hG' := goodF_cons hG
      have hH' := holdF_tail hH
      obtain ⟨D, r, o, hD, hr, hO, hod, hoe2, hoa, hW, hC⟩ := ih (hne hl) (.mk i bs ow') hd
        (by simpa [Frame.operators, Frame.bound] using hoe') how hF' hG' hH'
      subst hoe2 hoa
      have hlp : (l, al) ∈ o.e.parts.zip o.a.parts := by
        rw [Expr.parts_of_bodyOp hb, hp]; simp
      obtain ⟨c, hc, hcd, hcW, hcC, hce, hca⟩ :=
        (kidsW_operand_body (P := w.ctx.prog) (A := A) (N := N) (reg := reg) hb hp).2
      have S : Site w A (.mk i bs ow') os l al :=
        ⟨⟨Γ, ns, by simpa [Frame.operators, Frame.bound, Frame.owner, Frame.instance, hd, hoe', how]
          using OccR.operand ho hb hp, hF'⟩, hG', hH'⟩
      have hin : Inner w.ctx.prog A (Frame.mk i bs ow').instance.definition l al := by
        rw [show (Frame.mk i bs ow').instance.definition = d from hd]
        exact occR_part_inner ho hlp
      have heq : (Frame.mk i (((t, pos), o.e) :: bs) ow') = (Frame.mk i bs ow').extend o.e t pos :=
        rfl
      refine ⟨D, r, c, hD, hr, occO_sub _ _ _ _ _ _ _ (Nat.lt_succ_self _) hO c
        (occO_kid _ _ _ _ hc), hcd.trans hod, hce, hca, ?_, ?_⟩
      · intro X
        rw [hcW, heq]
        refine envOK_push (hW X) hb (r₀ := (al.rank, al.layer)) (fun _ => ?_) t pos
        exact cnt_struct F N hN _ l al o.W _ os al True (Nat.lt_succ_self _) S (notAbove_refl _)
          (hW al) (Or.inr hin)
      · intro hcon X
        have ⟨_, hcon'⟩ := concrete_tail hcon
        rw [hcC, heq]
        refine envOK_push (hC hcon' X) hb (r₀ := (al.rank, al.layer)) (fun _ => ?_) t pos
        exact cnt_structC F N hN _ true l al o.C _ os al True (Nat.lt_succ_self _) S
          (notAbove_refl _) (hC hcon' al) (Or.inr hin) fun _ => hcon'
  | @fallback Γ ns os oe ow l fb a pa f ho hp ih =>
    intro _ Φ hd hoe how hF hG hH
    obtain ⟨D, r, o, hD, hr, hO, hod, hoe', hoa, hW, hC⟩ :=
      ih (by simp [Expr.IsSizeOf]) Φ hd hoe how hF hG hH
    have hp' : (f, pa) ∈ o.e.parts.zip o.a.parts := by
      rw [hoe', hoa]
      simpa [Expr.parts] using hp
    obtain ⟨c, hc, hcd, hcW, hcC, hce, hca⟩ := kidsW_part_of (P := w.ctx.prog) (A := A) (N := N)
      (reg := reg) (by rw [hoe']; rfl) hp'
    refine ⟨D, r, c, hD, hr, occO_sub _ _ _ _ _ _ _ (Nat.lt_succ_self _) hO c
      (occO_kid _ _ _ _ hc), hcd.trans hod, hce, hca, ?_, ?_⟩
    · rw [hcW]; exact hW
    · rw [hcC]; exact hC

/-- An entry of a root of `d` is an entry of `occW`. -/
theorem mem_occW {P : Program} {A : Annotations} {N : Nat} {reg : Bool} {Fr : Nat → Nat} {d : Nat}
    {D : Definition} (hD : P.definitions[d]? = some D) {r : Expr × Ann} (hr : r ∈ D.roots A d)
    {o : Occ} (ho : o ∈ occO P A N reg (SizeOf.sizeOf r.1 + 1) (rootO P A N Fr d r)) :
    o ∈ occW P A N reg Fr := by
  have hlt : d < P.definitions.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hD
    cases hD
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hlt, ?_⟩
  simp only [occD, hD]
  exact List.mem_flatMap.mpr ⟨r, hr, ho⟩

/-- **The counts of every entry of `occW` bound its places** (`cnt_soundW`): a place at a site has an
entry of `occW` whose abstract count bounds it, and whose concrete count does at a concrete frame. -/
theorem cnt_soundW (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (reg : Bool) (Fr : Nat → Nat) {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann}
    (S : Site w A Φ os e a) (hs : ¬ e.IsSizeOf) :
    ∃ o ∈ occW w.ctx.prog A N reg Fr, o.d = Φ.instance.definition ∧ o.e = e ∧ o.a = a ∧
      CntOK w ⟨Φ, e⟩ (cnt w.ctx.prog A N o.W e a) ∧
      (Concrete Φ → CntOK w ⟨Φ, e⟩ (cntB w.ctx.prog A N true o.C e a)) := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  obtain ⟨D, r, o, hD, hr, hO, hod, hoe, hoa, hW, hC⟩ :=
    occW_chain F N hN hR reg Fr hocc hs Φ rfl rfl rfl hF S.gf S.lg
  refine ⟨o, mem_occW hD hr hO, hod, hoe, hoa, ?_, fun hcon => ?_⟩
  · exact cnt_struct F N hN _ e a o.W Φ os a True (Nat.lt_succ_self _) S (notAbove_refl _)
      (hW a) (Or.inl trivial)
  · exact cnt_structC F N hN _ true e a o.C Φ os a True (Nat.lt_succ_self _) S (notAbove_refl _)
      (hC hcon a) (Or.inl trivial) fun _ => hcon

end Lemma.Link.RoomCount.CntS
