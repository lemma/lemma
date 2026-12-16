module
public import Proofs.Room.ReadMax
public import Proofs.Query.RoomCountCntPos
public import Proofs.Query.RoomCountCntFar
public import Proofs.Query.RoomCountCntLen
public import Proofs.Bytes.Reads
public import Proofs.Bytes.MemoHigh

/-! **The reads of a record against `rd` and
`Occ.rrOne`**, the read count of every form.

A read of a place (`MayReadOwn`) is of one of the kinds of `RC` (`read_class`, by the rule of the
world that reads it):

- `part`: a part the rule reads (`readParts`: the operand of a list operator, no part of an
  application or a list, else every part);
- `size`, `name`: the one place a size or a name reads;
- `binder`, `arg`: the place of the thunk a binder or an argument is bound to;
- `member`: the member a projection reads in an instance its operand may be;
- `cond`: the body of a list operator (but `map`) at an element of the one list of its operand,
  which does not change (`AStepOwn.step`, `found`);
- `body0`: the body at the unknown element;
- `pick`: the place of an element of the list of a pick or of `unique`/`index`;
- `elem0`: the place of an element of the list of a binder at the position `0`;
- `key`: a member of the key of an instance an element of the list of `unique`/`index` forces to;
- `usize`: the size of a unit in an instance a factor may be.

Each kind is counted by the count of the part it goes through (`cnt_structC` at the parts, the
environment at a binder), and their sum is at most `Occ.rrOne` (`reads_le_rrOne`). A `given` reads
its argument, or its fallback, or what a supplied value reads, one of the three by its argument and
the request (`given_reads`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.BoundProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The kinds of the reads -/

/-- The parts the rule of an expression reads: the operand of a list operator; none of an
application or a list; else every part. -/
def readParts (e : Expr) : List Expr :=
  match e.bodyOp? with
  | some (l, _) => [l]
  | none =>
    match e with
    | .apply _ _ _ | .list _ _ => []
    | _ => e.parts

/-- **The kinds of the reads of a place** `⟨Φ, e⟩` of a world. -/
inductive RC (w : World) (Φ : Frame) (e : Expr) : Place → Prop where
  | part {x : Expr} (hx : x ∈ readParts e) : RC w Φ e ⟨Φ, x⟩
  | size {m u : Nat} {D : Definition} {x : Expr} (he : e = .sizeOf m u)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hs : D.size m u = some x) :
      RC w Φ e ⟨Φ, x⟩
  | name {l : Nat} {D : Definition} {m : MemberDecl} (he : e = .name l)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
      RC w Φ e ⟨Φ.instance.frame l, m.expr⟩
  | binder {k : Nat} {t : Thunk} {σ : Place} (he : e = .binder k) (ht : Φ.binders[k]? = some t)
      (hσ : σ ∈ t.reads) : RC w Φ e σ
  | member {x : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition}
      {m : MemberDecl} (he : e = .project x l ds ty) (hj : MayOut w ⟨Φ, x⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      RC w Φ e ⟨j.frame l, m.expr⟩
  | cond {l b : Expr} {v : Value} {ts : List Thunk} {i : Nat} {t : Thunk}
      (hb : e.bodyOp? = some (l, b)) (hnm : ∀ l' b', e ≠ .map l' b') (hc : ¬ w.Changes ⟨Φ, l⟩)
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts[i]? = some t) :
      RC w Φ e ⟨Φ.extend e t (i + 1), b⟩
  | body0 {l b : Expr} (hb : e.bodyOp? = some (l, b)) : RC w Φ e ⟨Φ.extend e (.pending l Φ) 0, b⟩
  | pick {l : Expr} {t : Thunk} {σ : Place}
      (hx : e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) (ht : ElemFrom w ⟨Φ, l⟩ t)
      (hσ : σ ∈ t.reads) : RC w Φ e σ
  | elem0 {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr} {t : Thunk} {σ : Place}
      (he : e = .binder k) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
      (ht : ElemFrom w ⟨Ψ, l⟩ t) (hσ : σ ∈ t.reads) : RC w Φ e σ
  | key {l : Expr} {t : Thunk} {j : Instance} {ps : List Place} {σ : Place}
      (hx : e = .unique l ∨ e = .index l) (ht : ElemFrom w ⟨Φ, l⟩ t)
      (hj : ForceOut w t (.val (.inst j))) (hk : keyPlaces w.ctx.prog j = some ps) (hσ : σ ∈ ps) :
      RC w Φ e σ
  | usize {fs : List (Expr × Nat × Nat × Int)} {f : Expr × Nat × Nat × Int} {j : Instance}
      (he : e = .unit fs) (hf : f ∈ fs) (hj : MayOut w ⟨Φ, f.1⟩ (.val (.inst j))) :
      RC w Φ e ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩

theorem readParts_bodyOp {e l b : Expr} (hb : e.bodyOp? = some (l, b)) : l ∈ readParts e := by
  simp [readParts, hb]

theorem readParts_of {e x : Expr} (hx : x ∈ e.parts) (hb : ∀ l b, e.bodyOp? = some (l, b) → x = l)
    (hal : ∀ f n args, e ≠ .apply f n args) (hl : ∀ es ty, e ≠ .list es ty) : x ∈ readParts e := by
  unfold readParts
  cases hbo : e.bodyOp? with
  | some p =>
    obtain ⟨l, b⟩ := p
    rw [hb l b hbo]
    exact List.mem_singleton_self _
  | none =>
    cases e <;> first
      | exact absurd rfl (hal _ _ _)
      | exact absurd rfl (hl _ _)
      | exact hx

theorem pick_of_readVia {e l : Expr}
    (hx : e = .first l ∨ e = .last l ∨ (∃ cnd, e = .find l cnd) ∨ e = .unique l ∨ e = .index l) :
    e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l := by
  rcases hx with rfl | rfl | ⟨cnd, rfl⟩ | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- A read of a step of the rule of a place that is no `map`, application, list or `given`, with
its reads outcomes of the world: one of the kinds. -/
theorem readVia_class {M : Memo} {pre : List Place} {Φ : Frame} {e : Expr} {σ : Place}
    (hM : ∀ r ∈ pre, ∀ o', M r = some o' → MayOut w r o')
    (hc : ∀ l b, e.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩)
    (hnm : ∀ l b, e ≠ .map l b) (hal : ∀ f n args, e ≠ .apply f n args)
    (hl : ∀ es ty, e ≠ .list es ty) (hng : ∀ l fb, e ≠ .given l fb)
    (h : StepPrefix.ReadVia w.ctx M pre ⟨Φ, e⟩ σ) : RC w Φ e σ := by
  cases h with
  | part hx hb => exact .part (readParts_of hx hb hal hl)
  | size he _ hD hs => exact .size he hD hs
  | «name» he hD hm => exact .name he hD hm
  | binder he ht hσ => exact .binder he ht hσ
  | arg he _ _ => exact absurd he (hng _ _)
  | member he hp hj hD hm => exact .member he (hM _ hp _ hj) hD hm
  | elem hb hp hl' hv ht => exact .cond hb hnm (hc _ _ hb) (hM _ hp _ hl') hv ht
  | pick hx hp hl' hv ht hσ =>
    exact .pick (pick_of_readVia hx) (.list (hM _ hp _ hl') hv ht) hσ
  | keyPlace hx hp hl' hv ht hj hrt hk hσ =>
    exact .key hx (.list (hM _ hp _ hl') hv ht)
      (forceOut_of_forces hj fun r hr => hM r (hrt r hr)) hk hσ
  | unitSize he hf hp hj => exact .usize he hf (hM _ hp _ hj)
  | supplied he _ _ _ _ _ => exact absurd he (hng _ _)

/-- **Every read of a place that is no `given` is of one of the kinds.** -/
theorem read_class {Φ : Frame} {e : Expr} {ρ : Place} (hng : ∀ l fb, e ≠ .given l fb)
    (h : MayReadOwn w ⟨Φ, e⟩ ρ) : RC w Φ e ρ := by
  cases h with
  | step h hr hρ =>
    cases h with
    | step hs _ hc _ =>
      obtain ⟨k, hk, he⟩ := List.getElem_of_mem hρ
      have hk' : _ = some ρ := List.getElem?_eq_some_iff.mpr ⟨hk, he⟩
      by_cases hsp : (∃ l b, e = .map l b) ∨ (∃ f n args, e = .apply f n args) ∨
          (∃ es ty, e = .list es ty)
      · rcases hsp with ⟨l, b, rfl⟩ | ⟨f, n, args, rfl⟩ | ⟨es, ty, rfl⟩
        · cases hs with
          | map hl _ =>
            simp only [List.mem_singleton] at hρ
            subst hρ
            exact .part (readParts_bodyOp rfl)
          | mapNone hl _ =>
            simp only [List.mem_singleton] at hρ
            subst hρ
            exact .part (readParts_bodyOp rfl)
        · cases hs
          simp at hρ
        · cases hs
          simp at hρ
      · refine readVia_class (fun r h o' hm => hr r (List.mem_of_mem_take h) o' hm) hc (fun l b h => hsp (Or.inl ⟨l, b, h⟩))
          (fun f n args h => hsp (Or.inr (Or.inl ⟨f, n, args, h⟩)))
          (fun es ty h => hsp (Or.inr (Or.inr ⟨es, ty, h⟩))) hng
          (StepPrefix.step_readVia hs hk')
    | supplied _ _ _ _ _ => exact absurd rfl (hng _ _)
    | member hj hD hm _ =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact .part (by simp [readParts, Expr.bodyOp?, Expr.parts])
      · rw [List.mem_singleton] at h1
        subst h1
        exact .member rfl hj hD hm
    | head hl hv hf =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact .part (by simp [readParts, Expr.bodyOp?, Expr.parts])
      · rw [StepPrefix.forces_reads' hf] at h1
        exact .pick (Or.inl rfl) (.list hl hv List.mem_cons_self) h1
    | tail hl hv ht hf =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · exact .part (by simp [readParts, Expr.bodyOp?, Expr.parts])
      · rw [StepPrefix.forces_reads' hf] at h1
        exact .pick (Or.inl rfl) (.list hl hv (List.mem_of_getLast? ht)) h1
    | found hl hv ht _ _ hf hch =>
      rcases List.mem_append.mp hρ with h1 | h1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact .part (readParts_bodyOp rfl)
        · unfold elementPlaces at h2
          obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h2
          have hi' : i < (List.take _ _).length := hi
          have hget : (List.take _ _)[i]? = some (List.take _ _)[i] := List.getElem?_eq_getElem hi'
          rw [List.getElem?_take] at hget
          split at hget
          · exact .cond rfl (fun _ _ h => by cases h) hch hl hv hget
          · simp at hi'
            omega
      · rw [StepPrefix.forces_reads' hf] at h1
        exact .pick (Or.inl rfl) (.list hl hv (List.mem_of_getElem? ht)) h1
    | keys hx hl hv hk _ =>
      rcases List.mem_cons.mp hρ with rfl | h1
      · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          exact .part (by simp [readParts, Expr.bodyOp?, Expr.parts])
      · have hx' : e = .unique _ ∨ e = .index _ := hx.imp (fun h => h.1) (fun h => h.1)
        rcases keysW_reads hk h1 with ⟨t, ht, h2⟩ | ⟨t, ht, j, ps, h2, h3, h4⟩
        · exact .pick (Or.inr hx') (.list hl hv ht) h2
        · exact .key hx' (.list hl hv ht) h2 h3 h4
  | listOf hb _ => exact .part (readParts_bodyOp hb)
  | body hb _ _ => exact .body0 hb
  | element hk ht => exact .elem0 rfl hk ht List.mem_cons_self
  | pick hx _ _ ht => exact .pick (Or.inl hx) ht List.mem_cons_self
  | keyElem hx _ _ ht => exact .pick (Or.inr hx) ht List.mem_cons_self
  | keyPlace hx _ _ ht hj hk hρ => exact .key hx ht hj hk hρ
  | supplied _ _ _ _ _ _ _ _ => exact absurd rfl (hng _ _)

/-! ## The count of each kind -/

theorem AtMost.ite {α : Type} {S : Set α} {n : Nat} {p : Prop} (h : AtMost S n)
    (hp : ∀ x ∈ S, p) : AtMost S (if p then n else 0) := by
  by_cases h' : p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
    exact h
  · exact AtMost.none (fun x hx => h' (hp x hx)) _

theorem thunk_reads_elemPl {π σ : Place} {t : Thunk} (ht : ElemFrom w π t) (hσ : σ ∈ t.reads) :
    σ ∈ ElemPl w π := by
  cases t with
  | ready v => simp [Thunk.reads] at hσ
  | pending x Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hσ
    subst hσ
    exact ht

theorem thunk_reads_one {t : Thunk} : ∀ σ ∈ t.reads, ∀ σ' ∈ t.reads, σ = σ' := by
  cases t <;> simp [Thunk.reads]

/-- The list of a pick, of `unique` or of `index` is its part `0`, which it reads. -/
theorem pick_part {e l : Expr} (h : e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) :
    e.parts[0]? = some l ∧ l ∈ readParts e := by
  rcases h with h | rfl | rfl
  · cases e <;> simp only [Expr.picksFrom?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp [readParts, Expr.parts, Expr.bodyOp?]
  · simp [readParts, Expr.parts, Expr.bodyOp?]
  · simp [readParts, Expr.parts, Expr.bodyOp?]

/-- The list operand of a list operator is its part `0`. -/
theorem bodyOp_part {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts[0]? = some l := by
  cases e <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem bodyOp_parts {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem bodyOp_notSizeOf {e l b : Expr} (h : e.bodyOp? = some (l, b)) : ¬ e.IsSizeOf := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.IsSizeOf]

theorem notGiven_of {e : Expr} (hng : ∀ l fb, e ≠ .given l fb) : ¬ e.IsGiven := by
  cases e <;> simp_all [Expr.IsGiven]

/-- The bounds of the kinds, by the counts `K i` of the parts, the elements `B k` of the list of
a binder at the position `0`, and the length `n` of the list of a list operator. -/
def cPart (e : Expr) : Nat := (readParts e).length
noncomputable def cSize (e : Expr) : Nat := if ∃ m u, e = .sizeOf m u then 1 else 0
noncomputable def cName (e : Expr) : Nat := if ∃ l, e = .name l then 1 else 0
noncomputable def cBind (e : Expr) : Nat := if ∃ k, e = .binder k then 1 else 0
def cElem0 (B : Nat → Nat) : Expr → Nat
  | .binder k => B k
  | _ => 0
noncomputable def cMember (K : Nat → Cnt) (e : Expr) : Nat :=
  if ∃ x l ds ty, e = .project x l ds ty then (K 0).v else 0
noncomputable def cCond (n : Nat) (e : Expr) : Nat :=
  if ∃ l b, e.bodyOp? = some (l, b) ∧ ∀ l' b', e ≠ .map l' b' then n else 0
noncomputable def cBody0 (e : Expr) : Nat := if ∃ l b, e.bodyOp? = some (l, b) then 1 else 0
noncomputable def cPick (K : Nat → Cnt) (e : Expr) : Nat :=
  if ∃ l, e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l then (K 0).el else 0
noncomputable def cKey (P : Program) (K : Nat → Cnt) (e : Expr) : Nat :=
  if ∃ l, e = .unique l ∨ e = .index l then (K 0).ei * κ P else 0
def cUsize (K : Nat → Cnt) : Expr → Nat
  | .unit fs => ((List.range fs.length).map fun j => (K j).v).sum
  | _ => 0

/-- **The reads of a record**, by kind. -/
noncomputable def readCnt (P : Program) (K : Nat → Cnt) (B : Nat → Nat) (n : Nat) (e : Expr) : Nat :=
  cPart e + cSize e + cName e + cBind e + cElem0 B e + cMember K e + cCond n e + cBody0 e +
    cPick K e + cKey P K e + cUsize K e

section kinds

variable {Φ : Frame} {e : Expr}

theorem part_atMost : AtMost {σ : Place | ∃ x ∈ readParts e, σ = ⟨Φ, x⟩} (cPart e) := by
  refine (AtMost.list (readParts e) (fun x => {σ : Place | σ = ⟨Φ, x⟩}) (fun _ => 1)
    (fun x _ => AtMost.singleton _)).mono (fun σ hσ => hσ) (by simp [cPart])

theorem size_atMost : AtMost {σ : Place | ∃ m u D x, e = .sizeOf m u ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.size m u = some x ∧ σ = ⟨Φ, x⟩}
    (cSize e) := by
  refine AtMost.ite (AtMost.sub_one fun σ hσ σ' hσ' => ?_) fun σ hσ0 => by obtain ⟨m, u, _, _, he, _⟩ := hσ0; exact ⟨m, u, he⟩
  obtain ⟨m, u, D, x, rfl, hD, hs, rfl⟩ := hσ
  obtain ⟨m', u', D', x', he, hD', hs', rfl⟩ := hσ'
  simp only [Expr.sizeOf.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hD] at hD'
  cases hD'
  rw [hs] at hs'
  cases hs'
  rfl

theorem name_atMost : AtMost {σ : Place | ∃ l D m, e = .name l ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    σ = ⟨Φ.instance.frame l, m.expr⟩} (cName e) := by
  refine AtMost.ite (AtMost.sub_one fun σ hσ σ' hσ' => ?_) fun σ hσ0 => by obtain ⟨l, _, _, he, _⟩ := hσ0; exact ⟨l, he⟩
  obtain ⟨l, D, m, rfl, hD, hm, rfl⟩ := hσ
  obtain ⟨l', D', m', he, hD', hm', rfl⟩ := hσ'
  simp only [Expr.name.injEq] at he
  subst he
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rfl

theorem bind_atMost : AtMost {σ : Place | ∃ k t, e = .binder k ∧ Φ.binders[k]? = some t ∧
    σ ∈ t.reads} (cBind e) := by
  refine AtMost.ite (AtMost.sub_one fun σ hσ σ' hσ' => ?_) fun σ hσ0 => by obtain ⟨k, _, he, _⟩ := hσ0; exact ⟨k, he⟩
  obtain ⟨k, t, rfl, ht, hσ⟩ := hσ
  obtain ⟨k', t', he, ht', hσ'⟩ := hσ'
  simp only [Expr.binder.injEq] at he
  subst he
  rw [ht] at ht'
  cases ht'
  exact thunk_reads_one σ hσ σ' hσ'

theorem elem0_atMost {B : Nat → Nat}
    (hB : ∀ k l Ψ op, e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ, l⟩) (B k)) :
    AtMost {σ : Place | ∃ k l Ψ op t, e = .binder k ∧
      Φ.bound[k]? = some ((.pending l Ψ, 0), op) ∧ ElemFrom w ⟨Ψ, l⟩ t ∧ σ ∈ t.reads}
      (cElem0 B e) := by
  by_cases hx : ∃ k, e = .binder k
  · obtain ⟨k, rfl⟩ := hx
    by_cases hb : ∃ l Ψ op, Φ.bound[k]? = some ((.pending l Ψ, 0), op)
    · obtain ⟨l, Ψ, op, hk⟩ := hb
      refine (hB k l Ψ op rfl hk).mono (fun σ hσ => ?_) le_rfl
      obtain ⟨k', l', Ψ', op', t, he, hk', ht, hσ⟩ := hσ
      simp only [Expr.binder.injEq] at he
      subst he
      rw [hk] at hk'
      simp only [Option.some.injEq, Prod.mk.injEq, Thunk.pending.injEq] at hk'
      obtain ⟨⟨⟨rfl, rfl⟩, -⟩, -⟩ := hk'
      exact thunk_reads_elemPl ht hσ
    · exact AtMost.none (fun σ hσ0 => by
        obtain ⟨k', l, Ψ, op, _, he, hk, _⟩ := hσ0
        simp only [Expr.binder.injEq] at he
        subst he
        exact hb ⟨l, Ψ, op, hk⟩) _
  · exact AtMost.none (fun σ hσ0 => by obtain ⟨k, _, _, _, _, he, _⟩ := hσ0; exact hx ⟨k, he⟩) _

theorem member_atMost {K : Nat → Cnt}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i)) :
    AtMost {σ : Place | ∃ x l ds ty j D m, e = .project x l ds ty ∧
      MayOut w ⟨Φ, x⟩ (.val (.inst j)) ∧ w.ctx.prog.definitions[j.definition]? = some D ∧
      D.member l = some m ∧ σ = ⟨j.frame l, m.expr⟩} (cMember K e) := by
  refine AtMost.ite ?_ fun σ hσ0 => by obtain ⟨x, l, ds, ty, _, _, _, he, _⟩ := hσ0; exact ⟨x, l, ds, ty, he⟩
  by_cases hx : ∃ x l ds ty, e = .project x l ds ty
  · obtain ⟨x, l, ds, ty, rfl⟩ := hx
    have hv := (hK 0 x rfl (Or.inr rfl)).v
    refine (AtMost.biUnion (f := fun j => {σ : Place | ∃ D m,
        w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
        σ = ⟨j.frame l, m.expr⟩}) hv fun j _ => AtMost.sub_one fun σ hσ σ' hσ' => ?_).mono
      (fun σ hσ => ?_) (by simp)
    · obtain ⟨D, m, hD, hm, rfl⟩ := hσ
      obtain ⟨D', m', hD', hm', rfl⟩ := hσ'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl
    · obtain ⟨x', l', ds', ty', j, D, m, he, hj, hD, hm, rfl⟩ := hσ
      simp only [Expr.project.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨j, hj, D, m, hD, hm, rfl⟩
  · exact AtMost.none (fun σ hσ0 => by obtain ⟨x, l, ds, ty, _, _, _, he, _⟩ := hσ0; exact hx ⟨x, l, ds, ty, he⟩) _

theorem cond_atMost {n : Nat}
    (hpin : ∀ l b, e.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hlen : ∀ l b v ts, e.bodyOp? = some (l, b) → MayOut w ⟨Φ, l⟩ (.val v) →
      v.asList? = some ts → ts.length ≤ n) :
    AtMost {σ : Place | ∃ l b v ts i t, e.bodyOp? = some (l, b) ∧ (∀ l' b', e ≠ .map l' b') ∧
      ¬ w.Changes ⟨Φ, l⟩ ∧ MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ ts[i]? = some t ∧
      σ = ⟨Φ.extend e t (i + 1), b⟩} (cCond n e) := by
  refine AtMost.ite ?_ fun σ hσ0 => by obtain ⟨l, b, _, _, _, _, hb, hnm, _⟩ := hσ0; exact ⟨l, b, hb, hnm⟩
  by_cases hex : ∃ l b v ts, e.bodyOp? = some (l, b) ∧ ¬ w.Changes ⟨Φ, l⟩ ∧
      MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts
  · obtain ⟨l, b, v, ts, hb, hc, hv, hts⟩ := hex
    refine (AtMost.list (List.range ts.length)
      (fun i => {σ : Place | ∃ t, ts[i]? = some t ∧ σ = ⟨Φ.extend e t (i + 1), b⟩})
      (fun _ => 1) (fun i _ => AtMost.sub_one ?_)).mono (fun σ hσ => ?_) ?_
    · intro x hx y hy
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨t', ht', rfl⟩ := hy
      rw [ht] at ht'
      cases ht'
      rfl
    · obtain ⟨l', b', v', ts', i, t, hb', -, -, hv', hts', ht, rfl⟩ := hσ
      rw [hb] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have := hpin _ _ hb hc _ _ hv hv'
      simp only [Outcome.val.injEq] at this
      subst this
      rw [hts] at hts'
      cases hts'
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp ht
      exact ⟨i, List.mem_range.mpr hlt, t, ht, rfl⟩
    · simpa using hlen l b v ts hb hv hts
  · exact AtMost.none (fun σ hσ0 => by
      obtain ⟨l, b, v, ts, _, _, hb, _, hc, hv, hts, _⟩ := hσ0
      exact hex ⟨l, b, v, ts, hb, hc, hv, hts⟩) _

theorem body0_atMost : AtMost {σ : Place | ∃ l b, e.bodyOp? = some (l, b) ∧
    σ = ⟨Φ.extend e (.pending l Φ) 0, b⟩} (cBody0 e) := by
  refine AtMost.ite (AtMost.sub_one fun σ hσ σ' hσ' => ?_) fun σ hσ0 => by obtain ⟨l, b, hb, _⟩ := hσ0; exact ⟨l, b, hb⟩
  obtain ⟨l, b, hb, rfl⟩ := hσ
  obtain ⟨l', b', hb', rfl⟩ := hσ'
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rfl

theorem pick_atMost {K : Nat → Cnt}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i)) :
    AtMost {σ : Place | ∃ l t, (e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) ∧
      ElemFrom w ⟨Φ, l⟩ t ∧ σ ∈ t.reads} (cPick K e) := by
  refine AtMost.ite ?_ fun σ hσ0 => by obtain ⟨l, _, hx, _⟩ := hσ0; exact ⟨l, hx⟩
  by_cases hx : ∃ l, e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l
  · obtain ⟨l, hx⟩ := hx
    have h0 := (pick_part hx).1
    refine (hK 0 l h0 (Or.inr rfl)).el.mono (fun σ hσ => ?_) le_rfl
    obtain ⟨l', t, hx', ht, hσ⟩ := hσ
    have h0' := (pick_part hx').1
    rw [h0] at h0'
    cases h0'
    exact thunk_reads_elemPl ht hσ
  · exact AtMost.none (fun σ hσ0 => by obtain ⟨l, _, hx', _⟩ := hσ0; exact hx ⟨l, hx'⟩) _

theorem key_atMost {K : Nat → Cnt}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i)) :
    AtMost {σ : Place | ∃ l t j ps, (e = .unique l ∨ e = .index l) ∧ ElemFrom w ⟨Φ, l⟩ t ∧
      ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ σ ∈ ps}
      (cKey w.ctx.prog K e) := by
  refine AtMost.ite ?_ fun σ hσ0 => by obtain ⟨l, _, _, _, hx, _⟩ := hσ0; exact ⟨l, hx⟩
  by_cases hx : ∃ l, e = .unique l ∨ e = .index l
  · obtain ⟨l, hx⟩ := hx
    have h0 := (pick_part (Or.inr hx)).1
    refine (AtMost.biUnion (f := fun j => {σ : Place | ∃ ps, keyPlaces w.ctx.prog j = some ps ∧
        σ ∈ ps}) (hK 0 l h0 (Or.inr rfl)).ei fun j _ => ?_).mono (fun σ hσ => ?_) le_rfl
    · by_cases hk : ∃ ps, keyPlaces w.ctx.prog j = some ps
      · obtain ⟨ps, hk⟩ := hk
        obtain ⟨D, hD, hlen⟩ := Lemma.Bytes.keyPlaces_length hk
        have hcap : D.key.length ≤ κ w.ctx.prog :=
          Lemma.Bytes.le_foldr_max_of_mem (List.mem_map_of_mem hD)
        refine ⟨ps.toFinset, fun σ hσ0 => ?_,
          (List.toFinset_card_le ps).trans (hlen.symm ▸ hcap)⟩
        obtain ⟨ps', hk', hσ⟩ := hσ0
        rw [hk] at hk'
        cases hk'
        exact List.mem_toFinset.mpr hσ
      · exact AtMost.none (fun σ hσ0 => by obtain ⟨ps, hk', _⟩ := hσ0; exact hk ⟨ps, hk'⟩) _
    · obtain ⟨l', t, j, ps, hx', ht, hj, hk, hσ⟩ := hσ
      have h0' := (pick_part (Or.inr hx')).1
      rw [h0] at h0'
      cases h0'
      exact ⟨j, ⟨t, ht, hj⟩, ps, hk, hσ⟩
  · exact AtMost.none (fun σ hσ0 => by obtain ⟨l, _, _, _, hx', _⟩ := hσ0; exact hx ⟨l, hx'⟩) _

theorem usize_atMost {K : Nat → Cnt}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i)) :
    AtMost {σ : Place | ∃ fs f j, e = .unit fs ∧ f ∈ fs ∧ MayOut w ⟨Φ, f.1⟩ (.val (.inst j)) ∧
      σ = ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩} (cUsize K e) := by
  by_cases hx : ∃ fs, e = .unit fs
  · obtain ⟨fs, rfl⟩ := hx
    refine (AtMost.list (List.range fs.length)
      (fun i => {σ : Place | ∃ f j, fs[i]? = some f ∧ MayOut w ⟨Φ, f.1⟩ (.val (.inst j)) ∧
        σ = ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩}) (fun i => (K i).v) (fun i _ => ?_)).mono
      (fun σ hσ => ?_) le_rfl
    · by_cases hf : ∃ f, fs[i]? = some f
      · obtain ⟨f, hf⟩ := hf
        have hp : (Expr.unit fs).parts[i]? = some f.1 := by
          simp [Expr.parts, hf]
        have hv := (hK i f.1 hp (Or.inl rfl)).v
        refine (AtMost.biUnion (f := fun j => {σ : Place |
            σ = ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩}) hv fun j _ =>
          AtMost.singleton _).mono (fun σ hσ => ?_) (by simp)
        obtain ⟨f', j, hf', hj, rfl⟩ := hσ
        rw [hf] at hf'
        cases hf'
        exact ⟨j, hj, rfl⟩
      · exact AtMost.none (fun σ hσ0 => by obtain ⟨f, _, hf', _⟩ := hσ0; exact hf ⟨f, hf'⟩) _
    · obtain ⟨fs', f, j, he, hf, hj, rfl⟩ := hσ
      simp only [Expr.unit.injEq] at he
      subst he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ⟨i, List.mem_range.mpr hi, _, j, List.getElem?_eq_getElem hi, hj, rfl⟩
  · exact AtMost.none (fun σ hσ0 => by obtain ⟨fs, _, _, he, _⟩ := hσ0; exact hx ⟨fs, he⟩) _

end kinds

/-- The same count covers the full classification, including the thunk
of a binder recalled by the element rules before its elements are read. -/
theorem classified_atMost {Φ : Frame} {e : Expr} {K : Nat → Cnt}
    {B : Nat → Nat} {n : Nat}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i))
    (hB : ∀ k l Ψ op, e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ, l⟩) (B k))
    (hpin : ∀ l b, e.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hlen : ∀ l b v ts, e.bodyOp? = some (l, b) → MayOut w ⟨Φ, l⟩ (.val v) →
      v.asList? = some ts → ts.length ≤ n) :
    AtMost {ρ | RC w Φ e ρ} (readCnt w.ctx.prog K B n e) := by
  refine ((((((((((part_atMost (Φ := Φ) (e := e)).union (size_atMost (w := w) (Φ := Φ) (e := e))).union
    (name_atMost (w := w) (Φ := Φ) (e := e))).union (bind_atMost (Φ := Φ) (e := e))).union
    (elem0_atMost hB)).union (member_atMost hK)).union (cond_atMost hpin hlen)).union
    (body0_atMost (Φ := Φ) (e := e))).union
    (pick_atMost hK)).union (key_atMost hK)).union (usize_atMost hK) |>.mono
    (fun ρ hρ => ?_) (by simp only [readCnt]; omega)
  rcases hρ with ⟨hx⟩ | ⟨he, hD, hs⟩ | ⟨he, hD, hm⟩ | ⟨he, ht, hσ⟩ |
      ⟨he, hj, hD, hm⟩ | ⟨hb, hnm, hc, hl, hv, ht⟩ | ⟨hb⟩ | ⟨hx, ht, hσ⟩ | ⟨he, hk, ht, hσ⟩ |
      ⟨hx, ht, hj, hk, hσ⟩ | ⟨he, hf, hj⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨_, hx, rfl⟩))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, he, hD, hs, rfl⟩)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, he, hD, hm, rfl⟩))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, he, ht, hσ⟩)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, _, _, _, he, hj, hD, hm, rfl⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, _, _, hb, hnm, hc, hl, hv, ht, rfl⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, hb, rfl⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨_, _, hx, ht, hσ⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, _, he, hk, ht, hσ⟩))))))
  · exact Or.inl (Or.inr ⟨_, _, _, _, hx, ht, hj, hk, hσ⟩)
  · exact Or.inr ⟨_, _, _, he, hf, hj, rfl⟩

/-- **The reads of a record at a place that is no `given`**: at most `readCnt` of its kinds, with
the counts `K i` of the parts it reads, the elements `B k` of the list of a binder at the
position `0`, a list operand that has one outcome when it does not change, of lists at most `n`
long. -/
theorem reads_atMost {Φ : Frame} {e : Expr} (hng : ∀ l fb, e ≠ .given l fb) {K : Nat → Cnt}
    {B : Nat → Nat} {n : Nat}
    (hK : ∀ i x, e.parts[i]? = some x → (e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ, x⟩ (K i))
    (hB : ∀ k l Ψ op, e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ, l⟩) (B k))
    (hpin : ∀ l b, e.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hlen : ∀ l b v ts, e.bodyOp? = some (l, b) → MayOut w ⟨Φ, l⟩ (.val v) →
      v.asList? = some ts → ts.length ≤ n) :
    AtMost {ρ | MayReadOwn w ⟨Φ, e⟩ ρ} (readCnt w.ctx.prog K B n e) := by
  exact (classified_atMost hK hB hpin hlen).mono (fun _ h => read_class hng h) le_rfl

/-- **`readCnt` with the counts of the planner is at most `Occ.rrOne`**, for every form but
`given`. -/
theorem readCnt_le_rrOne (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ)
    (hng : ∀ l fb, o.e ≠ .given l fb) :
    readCnt P (o.kidW P A N) (fun k => (o.W.ops.getD k Cnt.zero).el) o.al.length o.e ≤
      o.rrOne P A N := by
  obtain ⟨d, W, C, e, a, F, abs, pr⟩ := o
  cases e <;>
    simp_all [readCnt, cPart, cSize, cName, cBind, cElem0, cMember, cCond, cBody0, cPick, cKey,
      cUsize, readParts, Expr.parts, Expr.bodyOp?, Expr.picksFrom?, Occ.rrOne, Occ.rdW, Occ.kidW,
      Occ.al, rd0, rd, rd1, len] <;> omega

/-- The ranked operand is pinned when it does not change and its list
length fits the evidence. Both kinds of entry share this part of the proof. -/
theorem classified_site [ReadPolicy w.ctx.prog] (F : FamWorld w A L) (N : Nat)
    {o : Occ} {Φ : Frame} {ops : List (Nat × Nat)} {C : Check}
    (S : Site w A Φ ops o.e o.a C)
    (hng : ∀ l fb, o.e ≠ .given l fb)
    (kids : ∀ i x, o.e.parts[i]? = some x → (o.e.bodyOp? = none ∨ i = 0) →
      CntB w ⟨Φ, x⟩ (o.kidW w.ctx.prog A N i))
    (binder : ∀ k l Ψ op, o.e = .binder k → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
      AtMost (ElemPl w ⟨Ψ, l⟩) (o.W.ops.getD k Cnt.zero).el) :
    AtMost {ρ | RC w Φ o.e ρ} (o.rrOne w.ctx.prog A N) := by
  have H := F.hyp
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  have hr := hocc.ranked H.setup.planned.haccepted.hranked
  refine (classified_atMost (n := o.al.length) kids binder ?_ ?_).mono
    (fun _ h => h) (readCnt_le_rrOne _ _ _ o hng)
  · intro l b hb hc o₁ o₂ h₁ h₂
    have hgl := (ranked_operand H (S.good (bodyOp_notSizeOf hb)) (l := l)
      (Or.inl (by simp [hb]))).1
    exact pinned F hgl (fun hm => hc ((F.fix _ hgl).mpr hm)) h₁ h₂
  · intro l b v ts hb hl hv
    obtain ⟨al, ab, hp⟩ := two_parts (by rw [hr.length_eq, bodyOp_parts hb]; rfl)
    obtain ⟨-, -, Eel, T₀, hT, -, -⟩ := hr.body_inv hb hp
    have hPl : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ Φ.instance.definition Γ ns al :=
      ⟨(OccR.operand hocc hb hp).toOcc, hF⟩
    have := (TS.valTyW_elems (TS.mayOut_ok H hl v rfl (TS.not_rigid_of_asList hv) _ Γ ns al hPl _
      hT) hv).1
    simpa [Occ.al, hp] using this

/-- **The reads of a record at a site are at most `Occ.rrOne`**, for every form but `given`: the
parts it reads within their counts (`cnt_structC`, abstract), the elements of the list of a binder
at the position `0` within the count of the operand in the environment, the elements of a list
operand that does not change within the evidence of the operand (`pinned`, the typing). -/
theorem reads_le_rrOne [ReadPolicy w.ctx.prog] (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {o : Occ} {Φ : Frame} {ops : List (Nat × Nat)} {X : Ann} {ga : Prop}
    (S : Site w A Φ ops o.e o.a) (hX : NotAbove o.a X) (hE : EnvOK w A o.W Φ ops X ga)
    (hng : ∀ l fb, o.e ≠ .given l fb) :
    AtMost {ρ | MayReadOwn w ⟨Φ, o.e⟩ ρ} (o.rrOne w.ctx.prog A N) := by
  have H := F.hyp
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  have hr := hocc.ranked H.setup.planned.haccepted.hranked
  have hkid : ∀ i p, o.e.parts[i]? = some p → Site w A Φ ops p (o.a.parts.getD i default) →
      CntOK w ⟨Φ, p⟩ (o.kidW w.ctx.prog A N i) := by
    intro i p hi Sp
    simp only [Occ.kidW, kidCnt, hi]
    exact cnt_structC F N hN _ false p _ o.W Φ ops X ga (Nat.lt_succ_self _) Sp
      (Ranked.part_notAbove hr (part_mem H S hi) hX) hE (Or.inr (S.inner (part_mem H S hi)))
      (fun h => by cases h)
  refine (classified_site F N S hng ?_ ?_).mono (fun _ h => read_class hng h) le_rfl
  · intro i x hi hor
    cases hb : o.e.bodyOp? with
    | none => exact (hkid i x hi (site_part S hb (notGiven_of hng) (part_mem H S hi))).toCntB
    | some lb =>
      obtain ⟨l, b⟩ := lb
      have hi0 : i = 0 := hor.resolve_left fun h => by rw [hb] at h; cases h
      subst hi0
      obtain ⟨al, ab, hp⟩ := two_parts (by rw [hr.length_eq, bodyOp_parts hb]; rfl)
      have hx : x = l := by
        rw [bodyOp_part hb] at hi
        cases hi
        rfl
      subst hx
      exact (hkid 0 x hi (by rw [hp]; exact site_operand S hb hp)).toCntB
  · intro k l Ψ op he hk
    rw [he] at hr
    obtain ⟨i, bs, ow⟩ := Φ
    have hL : LegitBind w (outside i bs ow k) op (.pending l Ψ) 0 := by
      cases S.lg with
      | mk _ _ hbind => exact hbind k _ hk
    obtain ⟨l', b', hb', hcase⟩ := hL
    rcases hcase with ⟨-, ht, -⟩ | ⟨j', hj', -⟩
    · simp only [Thunk.pending.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have hop := hE.ops k _ _ op l b' hk hb' fun r hr' => by
        have h1 := Ranked.binder_inv hr hr'
        unfold NotAbove at hX
        unfold NotAboveP
        omega
      exact hop.el
    · omega

/-- At the position of a node, its occurrence counts the reads of every lifted non-`given` place. -/
theorem reads_le_rrOne_pos (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {lf : Frame → Frame} {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ}
    (hx : NodePos w A lf n o) {Φ : Frame} (hΦ : Φ ∈ n.2.2.2.2) {π : Place}
    (hl : lf π.frame = Φ) (he : π.expr = n.1) (hg : GoodP w A π)
    (hH : HoldF (LegitA w A) π.frame) (hng : ∀ l fb, π.expr ≠ .given l fb) :
    AtMost {ρ | MayReadOwn w π ρ} (o.rrOne w.ctx.prog A N) := by
  have hex := he.trans hx.1
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, -⟩ :=
    hx.2.2 Φ hΦ π.frame hl hg.inv.2 hH (RoomCount.goodP_instTyW hg)
  have S : Site w A π.frame os o.e o.a := ⟨⟨Γ, ns, hd ▸ hocc, hF⟩, hg.inv.2, hH⟩
  have hr := reads_le_rrOne F N hN S (notAbove_refl _) (hW o.a) (fun l fb h => hng l fb (hex.trans h))
  obtain ⟨Ψ, e⟩ := π
  change e = o.e at hex
  change AtMost {ρ | MayReadOwn w ⟨Ψ, o.e⟩ ρ} (o.rrOne w.ctx.prog A N) at hr
  simpa only [hex] using hr

/-- The occurrence of a non-`given` site charges its reads against the planner's record maximum. -/
theorem reads_le_rrmax (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann} (S : Site w A Φ os e a)
    (hs : ¬ e.IsSizeOf) (hng : ∀ l fb, e ≠ .given l fb) :
    AtMost {ρ | MayReadOwn w ⟨Φ, e⟩ ρ} (rrmax w.ctx.prog A N) := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  obtain ⟨D, r, o, hD, hr, hO, -, hoe, hoa, hW, -⟩ :=
    occW_chain F N hN hR false (w.ctx.prog.framesOf A N) hocc hs Φ rfl rfl rfl hF S.gf S.lg
  have ho : o ∈ occs w.ctx.prog A N := mem_occW hD hr hO
  have hmax : o.rrOne w.ctx.prog A N ≤ rrmax w.ctx.prog A N :=
    rrOne_le_rrmax ho
  subst hoe hoa
  exact (reads_le_rrOne F N hN S (notAbove_refl _) (hW o.a) hng).mono (fun _ h => h) hmax

/-- A synthetic size place reads at most its row. -/
theorem size_reads_atMost {Φ : Frame} {m u : Nat} :
    AtMost {ρ | MayReadOwn w ⟨Φ, .sizeOf m u⟩ ρ} 1 := by
  have hs : cSize (.sizeOf m u) = 1 := ite_eq_left ⟨m, u, rfl⟩
  refine (size_atMost (w := w) (Φ := Φ) (e := .sizeOf m u)).mono (fun ρ hρ => ?_) hs.le
  obtain ⟨Ψ, m', u', D, x, he, hD, hS, h⟩ := RoomCount.sizeOf_reads hρ
  cases he
  exact ⟨m, u, D, x, rfl, hD, hS, h⟩

/-! ## `given` -/

/-- **The reads of a `given` with nothing supplied**: the place of the thunk of its argument, or
its fallback when it has no argument. -/
theorem given_read_cases {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (hno : w.ctx.req (Φ.keyOf l) = none) (h : MayReadOwn w ⟨Φ, .given l fb⟩ ρ) :
    (∃ t, Φ.instance.argument l = some t ∧ ρ ∈ t.reads) ∨
      (Φ.instance.argument l = none ∧ ∃ e, fb = some e ∧ ρ = ⟨Φ, e⟩) := by
  cases h with
  | step h _ hρ =>
    cases h with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb hF =>
        rw [StepPrefix.forces_reads' hF] at hρ
        exact Or.inl ⟨_, hb, hρ⟩
      | givenSupplied _ _ _ hr _ =>
        rw [show w.ctx.req (Φ.instance.path ++ [.label l]) = none from hno] at hr
        cases hr
      | givenFallback hb _ _ =>
        rw [List.mem_singleton] at hρ
        exact Or.inr ⟨hb, _, rfl, hρ⟩
      | givenPresent _ _ => simp at hρ
    | supplied _ _ _ _ _ => simp at hρ
    | keys hx => rcases hx with ⟨he, -⟩ | ⟨he, -⟩ <;> cases he
  | listOf hb _ => simp [Expr.bodyOp?] at hb
  | body hb _ _ => simp [Expr.bodyOp?] at hb
  | pick hx _ _ _ => simp [Expr.picksFrom?] at hx
  | keyElem hx _ _ _ => rcases hx with h | h <;> cases h
  | keyPlace hx _ _ _ _ _ _ => rcases hx with h | h <;> cases h
  | supplied _ _ _ hr _ _ _ _ =>
    rw [hno] at hr
    cases hr

/-- A given with no request value reads at most its bound argument or its fallback. -/
theorem given_unsupplied_reads_atMost {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hr : w.ctx.req (Φ.keyOf l) = none) :
    AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ} 1 := by
  refine AtMost.sub_one fun x hx y hy => ?_
  rcases given_read_cases hr hx with ⟨t, ht, hxt⟩ | ⟨hn, e, hfe, rfl⟩ <;>
    rcases given_read_cases hr hy with ⟨t', ht', hyt⟩ | ⟨hn', e', hfe', rfl⟩
  · rw [ht] at ht'
    cases ht'
    exact thunk_reads_one x hxt y hyt
  · rw [ht] at hn'
    cases hn'
  · rw [hn] at ht'
    cases ht'
  · rw [hfe] at hfe'
    cases hfe'
    rfl

theorem rrOne_given_at (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) {l : Nat}
    {fb : Option Expr} (he : o.e = .given l fb) :
    o.rrOne P A N = max 1 (readSupply P A N o.W.d l) := by
  obtain ⟨d, W, C, e, a, F, abs, pr⟩ := o
  simp only at he
  subst he
  simp [Occ.rrOne, Occ.rdW, rd0, rd, rd1, Expr.bodyOp?]

theorem rrOne_given (P : Program) (A : Annotations) (N : Nat) (o : Occ) {l : Nat}
    {fb : Option Expr} (he : o.e = .given l fb) :
    o.rrOne P A N = max 1 (supRd P A N o.W.d l) :=
  rrOne_given_at P A N o he

/-- **The reads of a `given` at a site are at most `Occ.rrOne`**: one place (its argument, or its
fallback) when nothing is supplied for it; what a supplied value reads, at most `supRd`, when a
value is supplied (`hsup`). -/
theorem given_reads_le_rrOne (P : Program) (A : Annotations) (N : Nat) {o : Occ} {Φ : Frame}
    {l : Nat} {fb : Option Expr} (he : o.e = .given l fb)
    (hsup : ∀ rv, w.ctx.req (Φ.keyOf l) = some rv →
      AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ} (supRd P A N o.W.d l)) :
    AtMost {ρ | MayReadOwn w ⟨Φ, o.e⟩ ρ} (o.rrOne P A N) := by
  rw [rrOne_given P A N o he, he]
  cases hr : w.ctx.req (Φ.keyOf l) with
  | some rv => exact (hsup rv hr).mono (fun _ h => h) (le_max_right _ _)
  | none => exact (given_unsupplied_reads_atMost hr).mono (fun _ h => h) (le_max_left _ _)

end Lemma.Link.RoomCount.CntS
