module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsRecord
public import Proofs.Reasons.LengthsSecondary
public import Proofs.Plan.LengthsLong
public import Proofs.Plan.ScopeFitsB

/-! `lengths_reasons::root_failures`: the paths where `Long.FailsAt` holds in one root, each recorded
with its flag. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem lr_ann_size_node (r l n t : Nat) (ps : List Ann) :
    (Ann.node r l n t ps).size = 1 + (ps.map Ann.size).sum := by
  rw [Ann.size]
  congr 2
  exact List.attach_map_val (l := ps) (f := Ann.size)

/-- The number of nodes of `annSize` is `Ann.size`. -/
theorem lr_annSize_eq (n : Nat) : ∀ a : Ann, sizeOf a ≤ n → annSize a = a.size := by
  induction n with
  | zero => intro a h; cases a; simp at h
  | succ n ih =>
    intro a h
    cases a with
    | node r l n' t ps =>
      rw [annSize_eq, lr_ann_size_node]
      congr 2
      apply List.map_congr_left
      intro q hq
      apply ih q
      have h1 : sizeOf q < sizeOf ps := List.sizeOf_lt_of_mem hq
      have h2 : sizeOf (Ann.node r l n' t ps) = 1 + sizeOf r + sizeOf l + sizeOf n' + sizeOf t + sizeOf ps :=
        Ann.node.sizeOf_spec r l n' t ps
      omega

/-- What `secondary` says of a position, as `Long.SecondaryAt` reads it. -/
def LSec (P : Program) (dl : Nat) (e0 : Expr) (x0 : Ann) (p : LPos) : Prop :=
  p.item.ann.parts.length ≠ p.item.expr.parts.length ∨
    (¬ p.item.1 * p.item.ann.length ≤ p.item.ann.total ∧
      (∃ l fb, p.item.expr = .given l fb ∧ P.memberTy dl l = none) ∧ Ann.Fits x0 e0 ∧
      ∃ Γ' x, Walk P.NameStep p.path ⟨dl, []⟩ e0 Γ' x)

/-- The loop of `root_failures` over the failing positions. -/
theorem root_failures_loop_spec (hFlag : FlagLengths) (s : Slice plan.occurrences.Application)
    (rows : Usize) (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hinp : PlanInputs rp ra P A) (hP : ProgramRep rp P)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (e0 : Expr) (x0 : Ann) (fit : Bool)
    (hfit : fit = true ↔ Ann.Fits x0 e0) (hx0 : x0.size < nameLimit)
    {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (hL0 : L0.expr = e0)
    (nodes : alloc.vec.Vec plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T)
    (failing : alloc.vec.Vec Usize) (js : List Nat) (hjs : failing.val.map (·.val) = js)
    (hjsmem : ∀ i, i ∈ js ↔ LFl P A N dl T i)
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (hnd : (Fs.map (·.1)).Nodup)
    (hcap : Fs.length + js.length < Usize.max) :
    plan.lengths_reasons.root_failures_loop rp ra s rows d found nodes failing fit 0#usize ⦃ r =>
      ∃ Fs' : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        Fs'.length ≤ Fs.length + js.length ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ j ∈ js, ∃ p, T[j]? = some p ∧ p.path = ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ j ∈ js, ∃ p, T[j]? = some p ∧ p.path = ns ∧ LSec P dl e0 x0 p)) ⦄ := by
  have hlenj : failing.val.length = js.length := by rw [← hjs]; simp
  unfold plan.lengths_reasons.root_failures_loop plan.lengths_reasons.root_failures_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.lengths_reasons.Found × Usize) => js.length - q.2.val)
    (inv := fun q => q.2.val ≤ js.length ∧ ∃ Fs' : List (List Nat × Bool),
      List.Forall₂ LengthsFoundRep q.1.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        Fs'.length ≤ Fs.length + q.2.val ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨
          ∃ j ∈ js.take q.2.val, ∃ p, T[j]? = some p ∧ p.path = ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨
          ∃ j ∈ js.take q.2.val, ∃ p, T[j]? = some p ∧ p.path = ns ∧ LSec P dl e0 x0 p)))
  · rintro ⟨cur, k⟩ ⟨hk, Fk, hFk, hndk, hlk, hpk, htk⟩
    simp only at hk hFk hndk hlk hpk htk ⊢
    by_cases hlt : k < alloc.vec.Vec.len failing
    · simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      have hk' : k.val < failing.val.length := (vec_len_lt failing k).mp hlt
      obtain ⟨jj, hjj⟩ : ∃ jj, failing.val[k.val]? = some jj := ⟨failing.val[k.val], by simp [hk']⟩
      rw [vec_idx k hjj]
      simp only [bind_ok]
      have hjsk : js[k.val]? = some jj.val := by
        rw [← hjs]; simp [hjj]
      have hjin : jj.val ∈ js := List.mem_of_getElem? hjsk
      obtain ⟨p, hp, -, -⟩ := (hjsmem _).mp hjin
      obtain ⟨w, hw, hwrep⟩ := forall₂_getElem?' hT hp
      have hT' : List.Forall₂ (WalkedRep rp ra P A N dl) (alloc.vec.Vec.deref nodes).val T := by
        simpa using hT
      step with secondary_spec hFlag ⟨rp, ra, s, rows⟩ rp ra P A N hinp hP hl d dl hd e0 x0 fit hfit
        hx0 hE hL0 (alloc.vec.Vec.deref nodes) hT' jj p hp as ⟨sb, hsb⟩
      rw [vec_idx jj hw]
      simp only [bind_ok]
      have hfl := hFk.length_eq
      step with record_spec cur Fk hFk hndk (alloc.vec.Vec.deref w.path) p.path (by have h0 : List.Forall₂ NatRep w.path.val p.path := hwrep.path; simpa using h0) sb
        (by omega) as ⟨cur1, Fk1, hFk1, hnd1, hl1, hp1, ht1⟩
      step as ⟨k1, hk1⟩
      have htake : js.take (k.val + 1) = js.take k.val ++ [jj.val] := by
        rw [List.take_add_one, hjsk]; rfl
      refine ⟨by omega, ?_, by omega⟩
      refine ⟨Fk1, hFk1, hnd1, by omega, ?_, ?_⟩
      · intro ns
        rw [hp1 ns, hpk ns, hk1, htake]
        constructor
        · rintro ((h | ⟨j, hj, hh⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨j, List.mem_append_left _ hj, hh⟩
          · exact Or.inr ⟨jj.val, List.mem_append_right _ (List.mem_singleton_self _), p, hp, h.symm⟩
        · rintro (h | ⟨j, hj, hh⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_append.mp hj with hj | hj
            · exact Or.inl (Or.inr ⟨j, hj, hh⟩)
            · obtain ⟨p', hp', hpp⟩ := hh
              have hj' : j = jj.val := List.mem_singleton.mp hj
              subst hj'
              rw [hp] at hp'; cases hp'
              exact Or.inr hpp.symm
      · intro ns
        rw [ht1 ns, htk ns, hk1, htake]
        constructor
        · rintro ((h | ⟨j, hj, hh⟩) | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, List.mem_append_left _ hj, hh⟩
          · exact Or.inr ⟨jj.val, List.mem_append_right _ (List.mem_singleton_self _), p, hp,
              h1.symm, hsb.mp h2⟩
        · rintro (h | ⟨j, hj, hh⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_append.mp hj with hj | hj
            · exact Or.inl (Or.inr ⟨j, hj, hh⟩)
            · obtain ⟨p', hp', hpp, hsec⟩ := hh
              have hj' : j = jj.val := List.mem_singleton.mp hj
              subst hj'
              rw [hp] at hp'; cases hp'
              exact Or.inr ⟨hpp.symm, hsb.mpr hsec⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hkl : k.val = js.length := by
        have : ¬ k.val < failing.val.length := fun h => hlt ((vec_len_lt failing k).mpr h)
        omega
      rw [hkl, List.take_length] at hpk htk
      exact ⟨Fk, hFk, hndk, by omega, hpk, htk⟩
  · refine ⟨by simp, Fs, hFs, hnd, by simp, ?_, ?_⟩
    · intro ns; simp
    · intro ns; simp

/-- `root_failures`: the paths where `Long.FailsAt` holds in a root, added to those found, each once,
with the flag of `Long.SecondaryAt`. -/
theorem root_failures_spec (hFlag : FlagLengths) (lens : plan.lengths.Lengths)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hinp : PlanInputs rp ra P A) (hw : WfAnnotations ra) (hP : ProgramRep rp P)
    (hAll : AnnRepAll ra A)
    (hWf : WfProgram rp) (hRep : P.Representable) (hl : LengthsRep lens rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (frames : U128)
    (hF : frames.val = min (P.framesOf A N dl) planCap) (root : Usize) (e : Expr)
    (hexpr : ExprRep rp.exprs.nodes.val root.val e) (a : plan.AnnRef) (x : Ann)
    (hann : AnnRefRep ra a x) (hS : annSize x ≤ 4294967295) (hHas : P.HasExpr e)
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (hnd : (Fs.map (·.1)).Nodup)
    (hcap : Fs.length + 4294967295 < Usize.max) :
    plan.lengths_reasons.root_failures lens d frames (root, a) found ⦃ r =>
      ∃ Fs' : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val Fs' ∧ (Fs'.map (·.1)).Nodup ∧
        Fs'.length ≤ Fs.length + annSize x ∧
        (∀ ns, (∃ b, (ns, b) ∈ Fs') ↔ ((∃ b, (ns, b) ∈ Fs) ∨ Long.FailsAt P A N dl e x ns)) ∧
        (∀ ns, (ns, true) ∈ Fs' ↔ ((ns, true) ∈ Fs ∨ Long.SecondaryAt P A N dl e x ns)) ⦄ := by
  have hxsz : x.size < nameLimit := by
    have := annSize_ref_le hw hann
    rw [← lr_annSize_eq _ x le_rfl]
    unfold nameLimit
    omega
  have hcnt : ∀ u : Expr, u.Sub e → u.parts.length < nameLimit := by
    intro u hu
    obtain ⟨_, _, _, _, _, _, hcE, _⟩ := hRep.2.2.1
    exact (hcE u (hasExpr_of_sub hHas hu)).1
  obtain ⟨p, an, s, rows⟩ := lens
  have hl0 := hl
  obtain ⟨rfl, rfl, hxs, hrows⟩ := hl
  unfold plan.lengths_reasons.root_failures
  simp only []
  step with walk_spec ⟨p, an, s, rows⟩ p an P A N hw hP hAll hl0 d dl hd frames (P.framesOf A N dl)
    hF root e hexpr a x hann hS hcnt as ⟨nodes, T, hT, hE, hTlen⟩
  have hT' : List.Forall₂ (WalkedRep p an P A N dl) (alloc.vec.Vec.deref nodes).val T := by
    simpa using hT
  obtain ⟨failing, hfail, js, hjs, hjsnd, hjsmem⟩ := Lemma.Proofs.spec_imp_exists
    (failures_spec p an P A N dl T hE (alloc.vec.Vec.deref nodes) hT' (by omega))
  rw [hfail]
  simp only [bind_ok]
  obtain ⟨fit, hfitr, hfit⟩ := Decide.fits_proof p an P A root a e x hinp hHas hexpr hann
  rw [hfitr]
  simp only [bind_ok]
  have hjlen : js.length ≤ T.length := by
    have hsub : js ⊆ List.range T.length := by
      intro i hi
      obtain ⟨q, hq, -⟩ := (hjsmem i).mp hi
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1
    exact (List.Nodup.subperm hjsnd hsub).length_le.trans (by simp)
  refine spec_mono (root_failures_loop_spec hFlag s rows p an P A N hinp hP hl0 d dl hd e x fit hfit
    hxsz hE rfl nodes hT failing js hjs hjsmem found Fs hFs hnd (by omega)) ?_
  rintro r ⟨Fs', hF', hnd', hlen', hpres, htrue⟩
  refine ⟨Fs', hF', hnd', by omega, ?_, ?_⟩
  · intro ns
    rw [hpres ns]
    have := lengthsFailsAt_iff (c0 := (P.framesOf A N dl, false, [])) (n0 := (e, x)) hE P A N dl ns
    unfold Long.FailsAt
    rw [this]
    constructor
    · rintro (h | ⟨j, hj, q, hq, hpq⟩)
      · exact Or.inl h
      · obtain ⟨q', hq', h1, h2⟩ := (hjsmem j).mp hj
        rw [hq] at hq'; cases hq'
        exact Or.inr ⟨j, q, hq, hpq, h1, h2⟩
    · rintro (h | ⟨j, q, hq, hpq, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, (hjsmem j).mpr ⟨q, hq, h1, h2⟩, q, hq, hpq⟩
  · intro ns
    rw [htrue ns]
    have := longSecondaryAt_iff (c0 := (P.framesOf A N dl, false, [])) (n0 := (e, x)) hE P A N dl e x rfl rfl ns
    rw [this]
    constructor
    · rintro (h | ⟨j, hj, q, hq, hpq, hsec⟩)
      · exact Or.inl h
      · obtain ⟨q', hq', h1, h2⟩ := (hjsmem j).mp hj
        rw [hq] at hq'; cases hq'
        subst hpq
        exact Or.inr ⟨j, q, hq, rfl, h1, h2, hsec⟩
    · rintro (h | ⟨j, q, hq, hpq, h1, h2, hsec⟩)
      · exact Or.inl h
      · subst hpq
        exact Or.inr ⟨j, (hjsmem j).mpr ⟨q, hq, h1, h2⟩, q, hq, rfl, hsec⟩

end Lemma.Link
