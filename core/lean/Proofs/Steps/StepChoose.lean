module
public import Proofs.Steps.StepJunction

/-! Package S1: the rule of `choose` (`StepRefines.choose`): the conditions are read from the last
down (`Chooses`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

inductive COut where
  | done (rs : List Place) (o : Outcome)
  | need (π : Place)
  | stuck

open Classical in
/-- What the rule of `choose` reads and gives from a memo, for the branches in the order they are
read (the last first), as the Lean computes it. -/
noncomputable def CS (M : Memo) (Φ : Frame) (d : Expr) : List (Expr × Expr) → COut
  | [] =>
    match M ⟨Φ, d⟩ with
    | none => .need ⟨Φ, d⟩
    | some o => .done [⟨Φ, d⟩] o
  | (c, v) :: rest =>
    match M ⟨Φ, c⟩ with
    | none => .need ⟨Φ, c⟩
    | some o =>
      if o = .val (.bool true) then
        match M ⟨Φ, v⟩ with
        | none => .need ⟨Φ, v⟩
        | some ob => .done [⟨Φ, c⟩, ⟨Φ, v⟩] ob
      else if o = .val (.bool false) then
        match CS M Φ d rest with
        | .done rs o' => .done (⟨Φ, c⟩ :: rs) o'
        | .need q => .need q
        | .stuck => .stuck
      else if o.NoValue then .done [⟨Φ, c⟩] o
      else .stuck

theorem s1_cs_sound (M : Memo) (Φ : Frame) (d : Expr) :
    ∀ (bl : List (Expr × Expr)) (rs : List Place) (o : Outcome),
      CS M Φ d bl = .done rs o → Chooses M Φ bl d rs o
  | [], rs, o, h => by
    cases hm : M ⟨Φ, d⟩ with
    | none => simp [CS, hm] at h
    | some o' =>
      simp only [CS, hm, COut.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .default hm
  | (c, v) :: rest, rs, o, h => by
    cases hm : M ⟨Φ, c⟩ with
    | none => simp [CS, hm] at h
    | some o' =>
      by_cases ht : o' = .val (.bool true)
      · rw [ht] at hm
        cases hv : M ⟨Φ, v⟩ with
        | none => simp [CS, hm, hv] at h
        | some ob =>
          simp only [CS, hm, hv, ↓reduceIte, COut.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .isTrue hm hv
      · by_cases hf : o' = .val (.bool false)
        · rw [hf] at hm
          rcases hr : CS M Φ d rest with ⟨rs', o''⟩ | q | _
          · have h' : COut.done (⟨Φ, c⟩ :: rs') o'' = COut.done rs o := by
              simpa [CS, hm, hr] using h
            injection h' with h1 h2
            subst h1 h2
            exact .isFalse hm (s1_cs_sound M Φ d rest rs' o'' hr)
          · simp [CS, hm, hr] at h
          · simp [CS, hm, hr] at h
        · by_cases hn : o'.NoValue
          · simp only [CS, hm, ht, hf, hn, ↓reduceIte, COut.done.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .other hm hn
          · simp [CS, hm, ht, hf, hn] at h

theorem s1_cs_chooses {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) :
    ∀ {Φ : Frame} {d : Expr} {bl : List (Expr × Expr)} {rs' : List Place} {o' : Outcome},
    Chooses M' Φ bl d rs' o' →
    match CS M Φ d bl with
    | .done rs o => rs = rs' ∧ o = o'
    | .need q => ∃ pre post, rs' = pre ++ q :: post ∧ M q = none ∧ ∀ r ∈ pre, M r ≠ none
    | .stuck => False
  | _, _, _, _, _, .default (Φ := Φ) (d := d) hm => by
    cases hm0 : M ⟨Φ, d⟩ with
    | none => simp only [CS, hm0]; exact ⟨[], [], rfl, trivial, by simp⟩
    | some o0 =>
      have := hext _ _ hm0
      rw [hm] at this
      cases Option.some.inj this
      simp [CS, hm0]
  | _, _, _, _, _, .isTrue (Φ := Φ) (cond := c) (body := v) hc hb => by
    cases hm0 : M ⟨Φ, c⟩ with
    | none => simp only [CS, hm0]; exact ⟨[], [⟨Φ, v⟩], rfl, trivial, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm0
      rw [hc] at h1
      cases Option.some.inj h1
      cases hv0 : M ⟨Φ, v⟩ with
      | none =>
        simp only [CS, hm0, ↓reduceIte, hv0]
        exact ⟨[⟨Φ, c⟩], [], rfl, trivial, by simp [hm0]⟩
      | some ob0 =>
        have h2 := hext _ _ hv0
        rw [hb] at h2
        cases Option.some.inj h2
        simp [CS, hm0, hv0]
  | _, _, _, _, _, .isFalse (Φ := Φ) (cond := c) (body := v) (d := d) (rest := rest) hc hr => by
    have ih := s1_cs_chooses hext hr
    cases hm0 : M ⟨Φ, c⟩ with
    | none => simp only [CS, hm0]; exact ⟨[], _, rfl, trivial, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm0
      rw [hc] at h1
      cases Option.some.inj h1
      have hne : ¬ (Outcome.val (Value.bool false) = Outcome.val (Value.bool true)) := by simp
      rcases hcs : CS M Φ d rest with ⟨rs0, o1⟩ | q | _
      · rw [hcs] at ih
        simp only [CS, hm0, hne, ↓reduceIte, hcs]
        obtain ⟨rfl, rfl⟩ := ih
        exact ⟨rfl, rfl⟩
      · rw [hcs] at ih
        simp only [CS, hm0, hne, ↓reduceIte, hcs]
        obtain ⟨pre, post, hrs, hq, hpre⟩ := ih
        exact ⟨⟨Φ, c⟩ :: pre, post, by simp [hrs], hq, by
          intro r hr'
          simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · simp [hm0]
          · exact hpre r hr'⟩
      · rw [hcs] at ih
        exact ih.elim
  | _, _, _, _, _, .other (Φ := Φ) (cond := c) (body := v) hc hn => by
    cases hm0 : M ⟨Φ, c⟩ with
    | none => simp only [CS, hm0]; exact ⟨[], [], rfl, trivial, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm0
      rw [hc] at h1
      cases Option.some.inj h1
      simp only [CS, hm0]
      split_ifs with h1 h2
      · exact absurd h1 (fun e => hn _ e)
      · exact absurd h2 (fun e => hn _ e)
      · exact ⟨rfl, rfl⟩

theorem s1_branches_length {nodes : List ir.program.Node} :
    ∀ {bs : List ir.program.Branch} {bl : List (Expr × Expr)}, BranchesRep nodes bs bl →
    bs.length = bl.length
  | [], bl, h => by cases h; rfl
  | b :: xs, bl, h => by
    cases h with
    | cons hc hv hr => simp [s1_branches_length hr]

theorem s1_branches_get {nodes : List ir.program.Node} :
    ∀ {bs : List ir.program.Branch} {bl : List (Expr × Expr)}, BranchesRep nodes bs bl →
    ∀ {k : Nat} (hk : k < bs.length), ∃ x, bl[k]? = some x ∧
      ExprRep nodes (bs[k]).condition.val x.1 ∧ ExprRep nodes (bs[k]).value.val x.2
  | [], bl, h, k, hk => by simp at hk
  | b :: xs, bl, h, k, hk => by
    cases h with
    | @cons _ _ c v rest hc hv hr =>
      cases k with
      | zero => exact ⟨(c, v), by simp, by simpa using hc, by simpa using hv⟩
      | succ k =>
        obtain ⟨x, hx, h1, h2⟩ := s1_branches_get hr (k := k) (by simpa using hk)
        exact ⟨x, by simpa using hx, by simpa using h1, by simpa using h2⟩

/-- What the rule gives, with the places read so far in front. -/
noncomputable def CFl (M : Memo) (Φ : Frame) (d : Expr) (rs : List Place)
    (rem : List (Expr × Expr)) : COut :=
  match CS M Φ d rem with
  | .done r o => .done (rs ++ r) o
  | .need q => .need q
  | .stuck => .stuck

def CRel (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    eval.outcome.Stepped → COut → Prop
  | .Done reads o, .done rs oL =>
    List.Forall₂ (PlaceRep nodes cells) reads.val rs ∧ OutcomeRep nodes cells o oL
  | .Need p, .need π => PlaceRep nodes cells p π
  | _, _ => False

theorem s1_isBool_iff (b : Bool) (o : Outcome) : o.IsBool b = true ↔ o = .val (.bool b) := by
  cases o with
  | val v =>
    cases v <;> simp [Outcome.IsBool]
  | violation S h => simp [Outcome.IsBool]

theorem s1_cfl_false {M : Memo} {Φ : Frame} {d c v : Expr} {rest : List (Expr × Expr)}
    (rs : List Place) (h : M ⟨Φ, c⟩ = some (.val (.bool false))) :
    CFl M Φ d rs ((c, v) :: rest) = CFl M Φ d (rs ++ [⟨Φ, c⟩]) rest := by
  unfold CFl
  simp only [CS, h]
  have hne : ¬ (Outcome.val (Value.bool false) = Outcome.val (Value.bool true)) := by simp
  simp only [hne, ↓reduceIte]
  rcases CS M Φ d rest with ⟨r, o⟩ | q | _ <;> simp

theorem s1_choose_loop {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoRep nodes heap.cells.val memo es) {place : eval.outcome.Place}
    {Φ : Frame} (hfr : FrameRep nodes heap.cells.val place.frame.val Φ)
    (default : Usize) {d : Expr} (hd : ExprRep nodes default.val d)
    (branches : Slice ir.program.Branch) {bl : List (Expr × Expr)}
    (hbr : BranchesRep nodes branches.val bl) (hlenb : branches.val.length < Usize.max)
    (hns : CFl (Memo.ofEntries es) Φ d [] bl.reverse ≠ .stuck) :
    eval.steps.step_choose heap memo place default branches ⦃ r =>
      CRel nodes heap.cells.val r (CFl (Memo.ofEntries es) Φ d [] bl.reverse) ⦄ := by
  have hblen := s1_branches_length hbr
  unfold eval.steps.step_choose eval.steps.step_choose_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ branches.val.length ∧
      q.1.val.length + q.2.val ≤ branches.val.length ∧
      ∃ rs, List.Forall₂ (PlaceRep nodes heap.cells.val) q.1.val rs ∧
        CFl (Memo.ofEntries es) Φ d rs (bl.take q.2.val).reverse =
          CFl (Memo.ofEntries es) Φ d [] bl.reverse)
  · rintro ⟨reads, i⟩ ⟨hi, hl, rs, hr1, hJ⟩
    simp only at hi hl hJ ⊢
    unfold eval.steps.step_choose_loop.body
    have hplen : branches.val.length < Usize.max := hlenb
    by_cases hi0 : i > 0#usize
    · simp only [hi0, ↓reduceIte]
      have hipos : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨b, hb⟩
      obtain ⟨⟨c, v⟩, hbl, hc, hv⟩ := s1_branches_get hbr (k := i1.val) (by omega)
      rw [← hb] at hc hv
      have hrem : (bl.take i.val).reverse = (c, v) :: (bl.take i1.val).reverse := by
        rw [show i.val = i1.val + 1 by omega, List.take_add_one]
        simp [hbl]
      have hpc : PlaceRep nodes heap.cells.val ({ place with expr := b.condition } :
          eval.outcome.Place) ⟨Φ, c⟩ := ⟨hfr, hc⟩
      have hpv : PlaceRep nodes heap.cells.val ({ place with expr := b.value } :
          eval.outcome.Place) ⟨Φ, v⟩ := ⟨hfr, hv⟩
      step with s1_get_spec hwf hwe hm hpc as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        have hM : Memo.ofEntries es ⟨Φ, c⟩ = none := by
          cases hh : Memo.ofEntries es ⟨Φ, c⟩ <;> simp_all [OptOutcomeRep]
        rw [← hJ, hrem]
        simpa [CFl, CS, hM, CRel] using hpc
      | some o1 =>
        obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es ⟨Φ, c⟩ = some o' ∧
            OutcomeRep nodes heap.cells.val o1 o' := by
          cases hh : Memo.ofEntries es ⟨Φ, c⟩ <;> simp_all [OptOutcomeRep]
        have hlr : reads.val.length < Usize.max := by omega
        step as ⟨reads1, hreads1⟩
        rw [s1_is_bool heap hor true]
        simp only [bind_ok]
        by_cases hT : o'.IsBool true = true
        · simp only [hT, ↓reduceIte]
          have ho'T := (s1_isBool_iff true o').mp hT
          step with s1_get_spec hwf hwe hm hpv as ⟨o2, ho2⟩
          cases o2 with
          | none =>
            simp only [spec_ok]
            have hMv : Memo.ofEntries es ⟨Φ, v⟩ = none := by
              cases hh : Memo.ofEntries es ⟨Φ, v⟩ <;> simp_all [OptOutcomeRep]
            rw [← hJ, hrem]
            simp only [CFl, CS, hM, ho'T, hMv, ↓reduceIte, CRel]
            exact hpv
          | some ob =>
            obtain ⟨o'', hMv, hor2⟩ : ∃ o'', Memo.ofEntries es ⟨Φ, v⟩ = some o'' ∧
                OutcomeRep nodes heap.cells.val ob o'' := by
              cases hh : Memo.ofEntries es ⟨Φ, v⟩ <;> simp_all [OptOutcomeRep]
            have hlr1 : reads1.val.length < Usize.max := by rw [hreads1]; simp; omega
            step as ⟨reads2, hreads2⟩
            step with s1_copy_outcome ob as ⟨o3, ho3⟩
            subst ho3
            rw [← hJ, hrem]
            simp only [CFl, CS, hM, ho'T, hMv, ↓reduceIte, CRel]
            refine ⟨?_, hor2⟩
            rw [hreads2, hreads1]
            have := List.rel_append (List.rel_append hr1 (List.Forall₂.cons hpc .nil))
              (List.Forall₂.cons hpv .nil)
            simpa using this
        · rw [s1_is_bool heap hor false]
          simp only [bind_ok, hT, Bool.false_eq_true, ↓reduceIte]
          by_cases hF : o'.IsBool false = true
          · simp only [hF, ↓reduceIte, spec_ok]
            have ho'F := (s1_isBool_iff false o').mp hF
            refine ⟨by omega, by rw [hreads1]; simp; omega, ⟨rs ++ [⟨Φ, c⟩], ?_, ?_⟩, by omega⟩
            · rw [hreads1]
              exact List.rel_append hr1 (List.Forall₂.cons hpc .nil)
            · have hF' : Memo.ofEntries es ⟨Φ, c⟩ = some (.val (.bool false)) := by rw [hM, ho'F]
              have := s1_cfl_false (d := d) (v := v) (rest := (bl.take i1.val).reverse) rs hF'
              rw [← hJ, hrem, this]
          · simp only [hF, Bool.false_eq_true, ↓reduceIte]
            cases o1 with
            | Val v1 =>
              exfalso
              apply hns
              cases hor with
              | @val _ xv hv1 =>
                rw [← hJ, hrem]
                have h1 : ¬ (Outcome.val xv = Outcome.val (Value.bool true)) := fun e => hT
                  ((s1_isBool_iff true _).mpr e)
                have h2 : ¬ (Outcome.val xv = Outcome.val (Value.bool false)) := fun e => hF
                  ((s1_isBool_iff false _).mpr e)
                have h3 : ¬ (Outcome.val xv).NoValue := fun e => e xv rfl
                simp only [CFl, CS, hM, h1, h2, h3, ↓reduceIte]
            | Violation vs1 =>
              step with s1_copy_outcome (eval.outcome.Outcome.Violation vs1) as ⟨o2, ho2⟩
              subst ho2
              cases hor with
              | @violation _ ss hne hss =>
                have h1 : ¬ (Outcome.violation ss hne = Outcome.val (Value.bool true)) := by simp
                have h2 : ¬ (Outcome.violation ss hne = Outcome.val (Value.bool false)) := by simp
                have h3 : (Outcome.violation ss hne).NoValue := fun v e => by cases e
                rw [← hJ, hrem]
                simp only [CFl, CS, hM, h1, h2, h3, ↓reduceIte, CRel]
                rw [hreads1]
                exact ⟨List.rel_append hr1 (List.Forall₂.cons hpc .nil), .violation hne hss⟩
    · simp only [hi0, ↓reduceIte]
      have hi_zero : i.val = 0 := by scalar_tac
      have hpd : PlaceRep nodes heap.cells.val ({ place with expr := default } :
          eval.outcome.Place) ⟨Φ, d⟩ := ⟨hfr, hd⟩
      step with s1_get_spec hwf hwe hm hpd as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        have hM : Memo.ofEntries es ⟨Φ, d⟩ = none := by
          cases hh : Memo.ofEntries es ⟨Φ, d⟩ <;> simp_all [OptOutcomeRep]
        rw [← hJ, hi_zero]
        simpa [CFl, CS, hM, CRel] using hpd
      | some o1 =>
        obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es ⟨Φ, d⟩ = some o' ∧
            OutcomeRep nodes heap.cells.val o1 o' := by
          cases hh : Memo.ofEntries es ⟨Φ, d⟩ <;> simp_all [OptOutcomeRep]
        have hlr : reads.val.length < Usize.max := by omega
        step as ⟨reads1, hreads1⟩
        step with s1_copy_outcome o1 as ⟨o2, ho2⟩
        subst ho2
        rw [← hJ, hi_zero]
        simp only [List.take_zero, List.reverse_nil, CFl, CS, hM, CRel]
        rw [hreads1]
        exact ⟨List.rel_append hr1 (List.Forall₂.cons hpd .nil), hor⟩
  · refine ⟨by scalar_tac, by simp [alloc.vec.Vec.new], [], .nil, ?_⟩
    have : (Slice.len branches).val = bl.length := by
      simp [hblen]
    rw [this, List.take_length]

/-- A partial specification of a loop: when it ends, its result satisfies `post`. -/
theorem s1_loop_partial {α β : Type} (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r →
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ (n : Nat) (x : α), measure x = n → inv x → ∀ y, loop body x = ok y → post y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hinv y hy
    unfold loop at hy
    obtain ⟨cf, hcf, hrest⟩ := s1_bind_ok_inv hy
    have hb := hBody x hinv cf hcf
    cases cf with
    | done z =>
      have := s1_ok_inj hrest
      subst this
      exact hb
    | cont x' =>
      exact ih (measure x') (hx ▸ hb.2) x' rfl hb.1 y hrest

theorem s1_choose_stuck {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoRep nodes heap.cells.val memo es) {place : eval.outcome.Place}
    {Φ : Frame} (hfr : FrameRep nodes heap.cells.val place.frame.val Φ)
    (default : Usize) {d : Expr} (hd : ExprRep nodes default.val d)
    (branches : Slice ir.program.Branch) {bl : List (Expr × Expr)}
    (hbr : BranchesRep nodes branches.val bl)
    (hst : CFl (Memo.ofEntries es) Φ d [] bl.reverse = .stuck) :
    ∀ r, eval.steps.step_choose heap memo place default branches = ok r → False := by
  have hblen := s1_branches_length hbr
  unfold eval.steps.step_choose eval.steps.step_choose_loop
  intro r hr
  refine s1_loop_partial (fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => q.2.val)
    (fun q => q.2.val ≤ branches.val.length ∧
      ∃ rs, CFl (Memo.ofEntries es) Φ d rs (bl.take q.2.val).reverse =
          CFl (Memo.ofEntries es) Φ d [] bl.reverse) (fun _ => False) _ ?_ _ _ rfl ?_ r hr
  · rintro ⟨reads, i⟩ ⟨hi, rs, hJ⟩ y hy
    simp only at hi hJ ⊢
    unfold eval.steps.step_choose_loop.body at hy
    rw [hst] at hJ
    by_cases hi0 : i > 0#usize
    · simp only [hi0, ↓reduceIte] at hy
      have hipos : 0 < i.val := by scalar_tac
      have hsub : (i - 1#usize) ⦃ z => z.val = i.val - 1 ⦄ := by step*
      obtain ⟨i1, hsub', hi1⟩ := s1_spec_exists hsub
      rw [hsub'] at hy
      simp only [bind_ok] at hy
      have hlt : i1.val < branches.val.length := by omega
      have hix : Slice.index_usize branches i1 = ok (branches.val[i1.val]) := by
        simp [Slice.index_usize, hlt]
      rw [hix] at hy
      simp only [bind_ok] at hy
      obtain ⟨⟨c, v⟩, hbl, hc, hv⟩ := s1_branches_get hbr (k := i1.val) hlt
      have hrem : (bl.take i.val).reverse = (c, v) :: (bl.take i1.val).reverse := by
        rw [show i.val = i1.val + 1 by omega, List.take_add_one]
        simp [hbl]
      have hpc : PlaceRep nodes heap.cells.val ({ place with expr := branches.val[i1.val].condition } :
          eval.outcome.Place) ⟨Φ, c⟩ := ⟨hfr, hc⟩
      obtain ⟨og, hgg, hgr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hpc)
      rw [hgg] at hy
      cases og with
      | none =>
        simp only [bind_ok] at hy
        have hM : Memo.ofEntries es ⟨Φ, c⟩ = none := by
          cases hh : Memo.ofEntries es ⟨Φ, c⟩ <;> simp_all [OptOutcomeRep]
        rw [hrem] at hJ
        simp [CFl, CS, hM] at hJ
      | some o1 =>
        obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es ⟨Φ, c⟩ = some o' ∧
            OutcomeRep nodes heap.cells.val o1 o' := by
          cases hh : Memo.ofEntries es ⟨Φ, c⟩ <;> simp_all [OptOutcomeRep]
        simp only [bind_ok] at hy
        have hpv : PlaceRep nodes heap.cells.val ({ place with expr := branches.val[i1.val].value } :
            eval.outcome.Place) ⟨Φ, v⟩ := ⟨hfr, hv⟩
        obtain ⟨reads1, hp1, hy1⟩ := s1_bind_ok_inv hy
        rw [s1_is_bool heap hor true] at hy1
        simp only [bind_ok] at hy1
        by_cases hT : o'.IsBool true = true
        · have ho'T := (s1_isBool_iff true o').mp hT
          rw [hrem] at hJ
          cases hMv : Memo.ofEntries es ⟨Φ, v⟩ <;> simp [CFl, CS, hM, ho'T, hMv] at hJ
        · rw [s1_is_bool heap hor false] at hy1
          simp only [bind_ok, hT, Bool.false_eq_true, ↓reduceIte] at hy1
          by_cases hF : o'.IsBool false = true
          · simp only [hF, ↓reduceIte] at hy1
            have h' := s1_ok_inj hy1
            subst h'
            have ho'F := (s1_isBool_iff false o').mp hF
            have hF' : Memo.ofEntries es ⟨Φ, c⟩ = some (.val (.bool false)) := by rw [hM, ho'F]
            have := s1_cfl_false (d := d) (v := v) (rest := (bl.take i1.val).reverse) rs hF'
            refine ⟨⟨by show i1.val ≤ _; omega, ⟨rs ++ [⟨Φ, c⟩], ?_⟩⟩, by show i1.val < i.val; omega⟩
            rw [hst, ← this]
            rw [hrem] at hJ
            exact hJ
          · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hy1
            cases o1 with
            | Val v1 => simp at hy1
            | Violation vs1 =>
              cases hor with
              | @violation _ ss hne hss =>
                have h1 : ¬ (Outcome.violation ss hne = Outcome.val (Value.bool true)) := by simp
                have h2 : ¬ (Outcome.violation ss hne = Outcome.val (Value.bool false)) := by simp
                have h3 : (Outcome.violation ss hne).NoValue := fun v e => by cases e
                rw [hrem] at hJ
                simp [CFl, CS, hM, h1, h2, h3] at hJ
    · simp only [hi0, ↓reduceIte] at hy
      have hi_zero : i.val = 0 := by scalar_tac
      have hpd : PlaceRep nodes heap.cells.val ({ place with expr := default } :
          eval.outcome.Place) ⟨Φ, d⟩ := ⟨hfr, hd⟩
      obtain ⟨og, hgg, hgr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hpd)
      rw [hgg] at hy
      rw [hi_zero] at hJ
      simp only [List.take_zero, List.reverse_nil] at hJ
      cases og with
      | none =>
        have hM : Memo.ofEntries es ⟨Φ, d⟩ = none := by
          cases hh : Memo.ofEntries es ⟨Φ, d⟩ <;> simp_all [OptOutcomeRep]
        simp [CFl, CS, hM] at hJ
      | some o1 =>
        have hM : ∃ o', Memo.ofEntries es ⟨Φ, d⟩ = some o' := by
          cases hh : Memo.ofEntries es ⟨Φ, d⟩ <;> simp_all [OptOutcomeRep]
        obtain ⟨o', hM⟩ := hM
        simp [CFl, CS, hM] at hJ
  · exact ⟨by simp [hblen], [], by
      have : (Slice.len branches).val = bl.length := by
        simp [hblen]
      rw [this, List.take_length]⟩

theorem s1_chooses_mem {M : Memo} :
    ∀ {Φ : Frame} {d : Expr} {bl : List (Expr × Expr)} {rs : List Place} {o : Outcome},
    Chooses M Φ bl d rs o → ∀ r ∈ rs, M r ≠ none
  | _, _, _, _, _, .default hm => by intro r hr; simp at hr; subst hr; simp [hm]
  | _, _, _, _, _, .isTrue hc hb => by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [*]
  | _, _, _, _, _, .isFalse hc hr => by
    intro r hr'
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · simp [hc]
    · exact s1_chooses_mem hr r hr'
  | _, _, _, _, _, .other hc hn => by
    intro r hr; simp at hr; subst hr; simp [hc]

/-- The rule of `choose`. -/
theorem s1_choose_rule {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (default : Usize) {d : Expr} (hd : ExprRep ctx.program.exprs.nodes.val default.val d)
    (bs : alloc.vec.Vec ir.program.Branch) {bl : List (Expr × Expr)}
    (hbr : BranchesRep ctx.program.exprs.nodes.val bs.val bl) (hlenb : bs.val.length < Usize.max)
    {π : Place}
    (hnode : eval.steps.step ctx heap memo place = (do
      let s ← eval.steps.step_choose heap memo place default (alloc.vec.Vec.deref bs)
      ok (s, heap)))
    (hrule : ∀ M rs o, Chooses M Φ bl.reverse d rs o → Step c M π rs o)
    (hinv : ∀ M rs' o', Step c M π rs' o' → Chooses M Φ bl.reverse d rs' o') :
    S1Body ctx heap c memo es place π := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hbr' : BranchesRep ctx.program.exprs.nodes.val (alloc.vec.Vec.deref bs).val bl := by
    rw [s1_deref_val]; exact hbr
  by_cases hst : CFl (Memo.ofEntries es) Φ d [] bl.reverse = .stuck
  · unfold S1Body
    refine ⟨?_, ?_⟩
    · intro s heap' h
      rw [hnode] at h
      obtain ⟨s0, hs0, _⟩ := s1_bind_ok_inv h
      exact (s1_choose_stuck hwf hwe hm hfr default hd (alloc.vec.Vec.deref bs) hbr' hst s0 hs0).elim
    · intro M' rs' o' hext hs _
      have := s1_cs_chooses hext (hinv M' rs' o' hs)
      exfalso
      unfold CFl at hst
      cases hcs : CS (Memo.ofEntries es) Φ d bl.reverse <;> simp_all
  · obtain ⟨r, hr, hrel⟩ := s1_spec_exists (s1_choose_loop hwf hwe hm hfr default hd
      (alloc.vec.Vec.deref bs) hbr' (by rw [s1_deref_val]; exact hlenb) hst)
    have hex : eval.steps.step ctx heap memo place = ok (r, heap) := by
      rw [hnode, hr]; simp
    unfold S1Body
    simp only [hex]
    rcases hcs : CS (Memo.ofEntries es) Φ d bl.reverse with ⟨rs0, o0⟩ | q0 | _
    · have hJ : CFl (Memo.ofEntries es) Φ d [] bl.reverse = .done rs0 o0 := by simp [CFl, hcs]
      rw [hJ] at hrel
      cases r with
      | Done reads o =>
        have hch := s1_cs_sound _ Φ d bl.reverse rs0 o0 hcs
        have hdone : DoneRep ctx.program.exprs.nodes.val heap.cells.val reads o rs0 o0 := hrel
        refine ⟨?_, ?_⟩
        · intro s heap' h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          refine ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, _, hdone⟩, ?_⟩
          intro rs'' o'' hd'
          have e1 := Lists.placesFun hd'.1 hdone.1
          have e2 := Lists.outcomeFun hd'.2 hdone.2
          subst e1 e2
          exact ⟨hrule _ _ _ hch, by omega⟩
        · intro M' rs' o' hext hs _
          have := s1_cs_chooses hext (hinv M' rs' o' hs)
          rw [hcs] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨fun _ => ⟨reads, o, heap, rfl, hdone⟩,
            fun hn => absurd (s1_chooses_mem hch) hn⟩
      | Need p => simp [CRel] at hrel
    · have hJ : CFl (Memo.ofEntries es) Φ d [] bl.reverse = .need q0 := by simp [CFl, hcs]
      rw [hJ] at hrel
      cases r with
      | Done reads o => simp [CRel] at hrel
      | Need p =>
        have hrel' : PlaceRep ctx.program.exprs.nodes.val heap.cells.val p q0 := hrel
        refine ⟨?_, ?_⟩
        · intro s heap' h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          exact ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, hrel'⟩, by omega⟩
        · intro M' rs' o' hext hs _
          have := s1_cs_chooses hext (hinv M' rs' o' hs)
          rw [hcs] at this
          obtain ⟨pre, post, hrs, hM, hpre⟩ := this
          refine ⟨fun hc => ?_, fun _ => ?_⟩
          · exact absurd hM (hc q0 (by rw [hrs]; simp))
          · exact ⟨p, heap, q0, rfl, hrel', pre, post, hrs, hM, hpre⟩
    · exact absurd (by simp [CFl, hcs]) hst

/-- The branches of a `choose` of the program are fewer than `usize::MAX`: fewer than `nameLimit`
(`Program.Counted`: its parts, the default and two for each branch), on a 64-bit platform. The Rust
`Vec` of 16-byte branches has at most `isize::MAX / 16` of them; the Aeneas model of `Vec` does not
say it. -/
theorem choose_branches_small {c : Ctx} (hr : c.Representable) {d : Expr} {bl : List (Expr × Expr)}
    {ty : Ty} (hH : c.prog.HasExpr (.choose d bl ty)) : bl.length < Usize.max := by
  have h := hr.1.2.2.1.2.2.2.2.2.2.1 _ hH
  have h1 := h.1
  have hfl : ∀ bs : List (Expr × Expr), (bs.flatMap fun b => [b.1, b.2]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih,
        List.length_nil]; omega
  simp only [Expr.parts, List.length_cons, hfl] at h1
  have h3 : System.Platform.numBits = 64 := hr.1.1
  have hb : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalarTy.numBits, Usize.numBits]
  have hn : nameLimit = 2 ^ 32 := rfl
  rw [hb, h3]
  rw [hn] at h1
  omega

theorem StepRefines.choose_proof : StepRefines.choose :=
  fun ctx heap c L memo es place π henv hπ hfam _ hHas _ => by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | choose dx bx ty =>
    have hH : c.prog.HasExpr (.choose dx bx ty) := by
      rcases hHas with h | ⟨m, u, h⟩
      · exact h
      · exact absurd h (by simp)
    cases hex with
    | @choose _ dd bs t _ _ _ hn hd hb ht =>
      refine s1_choose_rule henv hfr dd hd bs hb
        (by rw [s1_branches_length hb]; exact choose_branches_small henv.2.2.1 hH) ?_
        (fun M rs o h => Step.choose h) (fun M rs' o' hs' => by
          cases hs' with
          | choose h => exact h)
      unfold eval.steps.step
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.choose])

end Lemma.Link
