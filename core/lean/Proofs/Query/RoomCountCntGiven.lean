module
public import Proofs.Query.RoomCountCntForms3

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 7: **a `given`**.

A `given` that an argument binds is its argument (`Karg`). One that no argument binds is its
fallback (`K₀`) or a value the request supplies, which has no instance; its elements are those of its
fallback, the rows it makes itself (`GivenRows`: the row at the position `0`, and the `n` rows a
request gives, `n ≤ N`), and supplied ready values that are no instance. The rows are of a member
whose type is a list of rows or of instances of one definition, whose counts `rowZero` and
`supplied` hold them: the row `0` beside the fallback, all `N + 1` rows otherwise. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- A value read from a request is no instance. -/
theorem readsSup_noInst {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o)
    {j : Instance} (ho : o = .val (.inst j)) : False := by
  cases T with
  | elem E => exact (readsSup_elem h ho).2 j rfl
  | list E =>
    cases h with
    | wrong => exact raise_not_val _ _ _ _ ho
    | list _ _ hs =>
      subst ho
      obtain ⟨vs, -, hf⟩ := strict_val_of hs
      cases hf
    | rowsInst => cases ho
    | rowsRow => cases ho
  | keyed S ps =>
    cases h with
    | wrong => exact raise_not_val _ _ _ _ ho

/-- The member type of a `given` whose rows it makes itself. -/
def RowsTy (P : Program) (d l dd : Nat) : Prop :=
  P.memberTy d l = some (.list (.inst {dd})) ∨ P.memberTy d l = some (.list (.row dd))

theorem rowsTy_of {P : Program} {d l dd : Nat} {D : Definition} {m : MemberDecl}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) : RowsTy P d l dd := by
  rcases hT with hT | hT
  · exact Or.inl (by simp [Program.memberTy, hD, hm, hT])
  · exact Or.inr (by simp [Program.memberTy, hD, hm, hT])

theorem rowsTy_counts {P : Program} {d l dd N : Nat} (h : RowsTy P d l dd) :
    rowZero P d l = ⟨0, 1, 1, 0, 1, 0⟩ ∧ supplied P N d l = ⟨1, N + 1, N + 1, 1, 1, 0⟩ := by
  rcases h with h | h <;> simp [rowZero, supplied, h]

/-- The rows a `given` makes itself: of a list type of rows, unbound, the row `0` or a row the
request gives. -/
theorem givenRows_inst {Φ : Frame} {l : Nat} {fb : Option Expr} {v : Value} {ts : List Thunk}
    {t : Thunk} (hG : GivenRows w ⟨Φ, .given l fb⟩ v) (hv : v.asList? = some ts) (ht : t ∈ ts)
    {j : Instance} (hf : ForceOut w t (.val (.inst j))) :
    Φ.instance.argument l = none ∧ ∃ dd, RowsTy w.ctx.prog Φ.instance.definition l dd ∧
      (j = .mk dd (Φ.keyOf l ++ [.position 0]) [] ∨
        ∃ n k, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) ∧ k < n ∧
          j = .mk dd (Φ.instance.path ++ [.label l, .position (k + 1)]) []) := by
  have hTy : ∀ {D : Definition} {m : MemberDecl} {dd : Nat},
      w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
      RowsTy w.ctx.prog Φ.instance.definition l dd := by
    intro D m dd hD hm hT
    rcases hT with hT | hT
    · exact Or.inl (by simp [Program.memberTy, hD, hm, hT])
    · exact Or.inr (by simp [Program.memberTy, hD, hm, hT])
  cases hG with
  | supplied hb hD hm _ hT =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    simp only [List.mem_singleton] at ht
    subst ht
    cases hf
    exact ⟨hb, _, hTy hD hm hT, Or.inl rfl⟩
  | rowsInst hb hD hm hr hT =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    cases hf
    exact ⟨hb, _, hTy hD hm hT, Or.inr ⟨_, k, hr, List.mem_range.mp hk, rfl⟩⟩

theorem givenRows_ty {Φ : Frame} {l : Nat} {fb : Option Expr} {v : Value}
    (hG : GivenRows w ⟨Φ, .given l fb⟩ v) : ∃ dd, RowsTy w.ctx.prog Φ.instance.definition l dd := by
  cases hG with
  | supplied _ hD hm _ hT => exact ⟨_, rowsTy_of hD hm hT⟩
  | rowsInst _ hD hm _ hT => exact ⟨_, rowsTy_of hD hm hT⟩

theorem rowsTy_unique {P : Program} {d l dd dd' : Nat} (h : RowsTy P d l dd)
    (h' : RowsTy P d l dd') : dd = dd' := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;> simp at h' <;> exact h'

/-- The instances of the rows a `given` makes itself: at most `n + 1` when the request gives `n`
rows, at most one otherwise. -/
theorem givenRows_card {Φ : Frame} {l : Nat} {fb : Option Expr} (N : Nat)
    (hN : ∀ n, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) → n ≤ N) :
    AtMost {j | ∃ v ts t, GivenRows w ⟨Φ, .given l fb⟩ v ∧ v.asList? = some ts ∧ t ∈ ts ∧
      ForceOut w t (.val (.inst j))} (N + 1) := by
  by_cases hex : ∃ dd, RowsTy w.ctx.prog Φ.instance.definition l dd
  · obtain ⟨dd, hdd⟩ := hex
    let f : Nat → Instance := fun k => .mk dd (Φ.instance.path ++ [.label l, .position (k + 1)]) []
    by_cases hr : ∃ n, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n)
    · obtain ⟨n, hn⟩ := hr
      refine ⟨insert (.mk dd (Φ.keyOf l ++ [.position 0]) []) ((Finset.range n).image f),
        fun j hj => ?_, ?_⟩
      · obtain ⟨v, ts, t, hG, hv, ht, hf⟩ := hj
        obtain ⟨-, dd', hdd', h⟩ := givenRows_inst hG hv ht hf
        cases rowsTy_unique hdd hdd'
        rcases h with rfl | ⟨n', k, hn', hk, rfl⟩
        · exact Finset.mem_insert_self _ _
        · rw [hn] at hn'
          cases hn'
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      · calc _ ≤ ((Finset.range n).image f).card + 1 := Finset.card_insert_le _ _
          _ ≤ n + 1 := by
            have := Finset.card_image_le (s := Finset.range n) (f := f)
            simp only [Finset.card_range] at this
            omega
          _ ≤ N + 1 := by have := hN n hn; omega
    · refine (AtMost.singleton (Instance.mk dd (Φ.keyOf l ++ [.position 0]) [])).mono
        (fun j hj => ?_) (by omega)
      obtain ⟨v, ts, t, hG, hv, ht, hf⟩ := hj
      obtain ⟨-, dd', hdd', h⟩ := givenRows_inst hG hv ht hf
      cases rowsTy_unique hdd hdd'
      rcases h with rfl | ⟨n', k, hn', -, -⟩
      · rfl
      · exact absurd ⟨n', hn'⟩ hr
  · refine AtMost.none (fun j hj => ?_) _
    obtain ⟨v, ts, t, hG, hv, ht, hf⟩ := hj
    obtain ⟨-, dd', hdd', -⟩ := givenRows_inst hG hv ht hf
    exact hex ⟨dd', hdd'⟩

/-- The elements of an unbound `given`: those of its fallback when the request gives no value,
the rows it makes itself, or supplied ready values that are no instance. -/
theorem given_elem (F : FamWorld w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) {t : Thunk} (h : ElemFrom w ⟨Φ, .given l fb⟩ t) :
    (∃ x Ψ, Φ.instance.argument l = some (.pending x Ψ) ∧ ElemFrom w ⟨Ψ, x⟩ t) ∨
      (∃ f, fb = some f ∧ Φ.instance.argument l = none ∧
        w.ctx.req (Φ.instance.path ++ [.label l]) = none ∧ ElemFrom w ⟨Φ, f⟩ t) ∨
      (∃ v ts, GivenRows w ⟨Φ, .given l fb⟩ v ∧ v.asList? = some ts ∧ t ∈ ts) ∨ SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, hv, ht⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf ht =>
      obtain ⟨e, Ψ, hb, rfl⟩ := hf
      exact Or.inl ⟨e, Ψ, hb, ht⟩
    | fallback hb hr _ ht => exact Or.inr (Or.inl ⟨_, rfl, hb, hr, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v, ts, hG, hv, ht⟩))
  · cases h'
  · exact Or.inr (Or.inr (Or.inr hS))
  · cases hL
  · cases h'

/-- The instances of a `given`: those of its argument, or of its fallback. -/
theorem given_inst {Φ : Frame} {l : Nat} {fb : Option Expr} {j : Instance}
    (h : MayOut w ⟨Φ, .given l fb⟩ (.val (.inst j))) :
    (∃ t, Φ.instance.argument l = some t ∧ ForceOut w t (.val (.inst j))) ∨
      ∃ f, fb = some f ∧ Φ.instance.argument l = none ∧
        w.ctx.req (Φ.instance.path ++ [.label l]) = none ∧ MayOut w ⟨Φ, f⟩ (.val (.inst j)) := by
  rcases inst_step h with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs with
      | givenBound hb hF => exact Or.inl ⟨_, hb, (forceOutC_of_forces hF (fun y hy => hy) hr).1⟩
      | givenSupplied _ _ _ _ hR => exact absurd (readsSup_noInst hR rfl) id
      | givenFallback hb hrq hM =>
        exact Or.inr ⟨_, rfl, hb, hrq, hr _ (List.mem_singleton_self _) _ hM⟩
    | supplied _ _ _ _ hS => cases hS
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- The count of the fallback of a `given` with the row `0` beside it. -/
noncomputable def fbCnt (P : Program) (d l : Nat) (fb : Option Expr) (K₀ : Cnt) : Cnt :=
  match fb with
  | some _ => Cnt.add K₀ (rowZero P d l)
  | none => Cnt.zero

/-- The counts a `given` takes the greatest of (`cntF`). -/
noncomputable def givenSup (P : Program) (N d l : Nat) (fb : Option Expr) (K₀ Karg : Cnt) : Cnt :=
  Cnt.sup (Cnt.sup (fbCnt P d l fb K₀) Karg) (supplied P N d l)

/-- The count of a `given` (`cntF`). -/
noncomputable def givenC (P : Program) (N d l : Nat) (fb : Option Expr) (K₀ Karg : Cnt) : Cnt :=
  ⟨max (givenSup P N d l fb K₀ Karg).v 1, (givenSup P N d l fb K₀ Karg).ei,
    (givenSup P N d l fb K₀ Karg).el, (givenSup P N d l fb K₀ Karg).fa + 1,
    (givenSup P N d l fb K₀ Karg).ee, (givenSup P N d l fb K₀ Karg).fe⟩

/-- **The sets of a `given`**: its argument, or its fallback with the row `0`, or the rows it makes
itself. -/
theorem cntB_given (F : FamWorld w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) {K₀ Karg : Cnt} (N : Nat)
    (hF : ∀ f, fb = some f → CntB w ⟨Φ, f⟩ K₀)
    (hA : ∀ x Ψ, Φ.instance.argument l = some (.pending x Ψ) → CntB w ⟨Ψ, x⟩ Karg)
    (hN : ∀ n, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) → n ≤ N) :
    CntB w ⟨Φ, .given l fb⟩ (givenC w.ctx.prog N Φ.instance.definition l fb K₀ Karg) := by
  unfold givenC
  generalize hcg : givenSup w.ctx.prog N Φ.instance.definition l fb K₀ Karg = c
  have hc : c = Cnt.sup (Cnt.sup (fbCnt w.ctx.prog Φ.instance.definition l fb K₀) Karg)
      (supplied w.ctx.prog N Φ.instance.definition l) := by rw [← hcg]; rfl
  cases hb : Φ.instance.argument l with
  | some t =>
    obtain ⟨x, Ψ, rfl⟩ := good_argument hg hb
    have hK := hA x Ψ hb
    refine CntB.mono (k := Karg) (cntB_of1 hK (fun j hj => ?_) (fun t ht => ?_)) ?_
    · rcases given_inst hj with ⟨t, ht, hf⟩ | ⟨f, -, hb', -, -⟩
      · rw [hb] at ht
        cases ht
        cases hf with
        | pending h => exact h
      · rw [hb] at hb'
        cases hb'
    · rcases given_elem F hg ht with ⟨x', Ψ', hb', h⟩ | ⟨f, -, hb', -⟩ | ⟨v, ts, hG, -⟩ | hS
      · rw [hb] at hb'
        cases hb'
        exact Or.inl h
      · rw [hb] at hb'
        cases hb'
      · cases hG <;> simp_all
      · exact Or.inr hS
    · rw [hc]
      simp only [Cnt.Le, Cnt.sup]
      omega
  | none =>
    by_cases hfb : ∃ f, fb = some f ∧ w.ctx.req (Φ.instance.path ++ [.label l]) = none
    · obtain ⟨f, rfl, hrq⟩ := hfb
      have hK := hF f rfl
      have hiF : ∀ j, MayOut w ⟨Φ, .given l (some f)⟩ (.val (.inst j)) →
          MayOut w ⟨Φ, f⟩ (.val (.inst j)) := by
        intro j hj
        rcases given_inst hj with ⟨t, ht, -⟩ | ⟨f', hf', -, -, h⟩
        · rw [hb] at ht
          cases ht
        · cases hf'
          exact h
      by_cases hrt : ∃ dd, RowsTy w.ctx.prog Φ.instance.definition l dd
      · obtain ⟨dd, hdd⟩ := hrt
        obtain ⟨hz, hs⟩ := rowsTy_counts (N := N) hdd
        simp only [fbCnt] at hc
        rw [hz, hs] at hc
        simp only [Cnt.add, Cnt.sup] at hc
        rw [hc]
        refine ⟨(hK.v.mono (fun j hj => hiF j hj) le_rfl).mono (fun _ h => h) (by simp only; omega),
          ?_, ?_, ?_⟩
        · refine (AtMost.of_or hK.ei (AtMost.singleton
            (Instance.mk dd (Φ.keyOf l ++ [.position 0]) [])) fun j hj => ?_).mono
            (fun _ h => h) (by simp only; omega)
          obtain ⟨t, ht, hf⟩ := hj
          rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | ⟨f', hf', -, -, h⟩ |
              ⟨v, ts, hG, hv, ht'⟩ | hS
          · rw [hb] at hb'
            cases hb'
          · cases hf'
            exact Or.inl ⟨t, h, hf⟩
          · obtain ⟨-, dd', hdd', h⟩ := givenRows_inst hG hv ht' hf
            cases rowsTy_unique hdd hdd'
            rcases h with rfl | ⟨n, k, hn, -, -⟩
            · exact Or.inr rfl
            · rw [hrq] at hn
              cases hn
          · exact absurd hf (supScalar_tInst hS j)
        · refine hK.el.mono (fun σ hσ => ?_) (by simp only; omega)
          rcases given_elem F hg hσ with ⟨x', Ψ', hb', -⟩ | ⟨f', hf', -, -, h⟩ |
              ⟨v, ts, hG, hv, ht'⟩ | ⟨x, h1, -⟩
          · rw [hb] at hb'
            cases hb'
          · cases hf'
            exact h
          · obtain ⟨x, hx⟩ := givenRows_ready hG hv _ ht'
            cases hx
          · cases h1
        · intro t ht
          rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | ⟨f', hf', -, -, h⟩ |
              ⟨v, ts, hG, hv, ht'⟩ | hS
          · rw [hb] at hb'
            cases hb'
          · cases hf'
            exact (hK.ee t h).mono (fun _ h => h) (by simp only; omega)
          · obtain ⟨x, rfl⟩ := givenRows_ready hG hv t ht'
            exact tInst_ready_le.mono (fun _ h => h) (by simp only; omega)
          · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
      · refine CntB.mono (k := K₀) (cntB_of1 hK hiF (fun t ht => ?_)) ?_
        · rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | ⟨f', hf', -, -, h⟩ |
              ⟨v, ts, hG, -⟩ | hS
          · rw [hb] at hb'
            cases hb'
          · cases hf'
            exact Or.inl h
          · exact absurd (givenRows_ty hG) hrt
          · exact Or.inr hS
        · rw [hc]
          simp only [Cnt.Le, Cnt.sup, Cnt.add, fbCnt]
          omega
    · have hnf : ∀ t, ¬ (∃ f, fb = some f ∧ Φ.instance.argument l = none ∧
          w.ctx.req (Φ.instance.path ++ [.label l]) = none ∧ ElemFrom w ⟨Φ, f⟩ t) := by
        rintro t ⟨f, hf, -, hrq, -⟩
        exact hfb ⟨f, hf, hrq⟩
      have hni : ∀ j, ¬ MayOut w ⟨Φ, .given l fb⟩ (.val (.inst j)) := by
        intro j hj
        rcases given_inst hj with ⟨t, ht, -⟩ | ⟨f', hf', -, hrq, -⟩
        · rw [hb] at ht
          cases ht
        · exact hfb ⟨f', hf', hrq⟩
      by_cases hrt : ∃ dd, RowsTy w.ctx.prog Φ.instance.definition l dd
      · obtain ⟨dd, hdd⟩ := hrt
        obtain ⟨-, hs⟩ := rowsTy_counts (N := N) hdd
        have hsup : Cnt.Le ⟨0, N + 1, 0, 0, 1, 0⟩ ⟨max c.v 1, c.ei, c.el, c.fa + 1, c.ee, c.fe⟩ := by
          rw [hc, hs]
          simp only [Cnt.Le, Cnt.sup]
          omega
        refine CntB.mono (k := ⟨0, N + 1, 0, 0, 1, 0⟩) ⟨AtMost.none (fun j hj => hni j hj) _, ?_,
          ?_, ?_⟩ hsup
        · refine (givenRows_card (fb := fb) N hN).mono (fun j hj => ?_) le_rfl
          obtain ⟨t, ht, hf⟩ := hj
          rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | h | ⟨v, ts, hG, hv, ht'⟩ | hS
          · rw [hb] at hb'
            cases hb'
          · exact absurd h (hnf t)
          · exact ⟨v, ts, t, hG, hv, ht', hf⟩
          · exact absurd hf (supScalar_tInst hS j)
        · refine AtMost.none (fun σ hσ => ?_) _
          rcases given_elem F hg hσ with ⟨x', Ψ', hb', -⟩ | h | ⟨v, ts, hG, hv, ht'⟩ |
              ⟨x, h1, -⟩
          · rw [hb] at hb'
            cases hb'
          · exact hnf _ h
          · obtain ⟨x, hx⟩ := givenRows_ready hG hv _ ht'
            cases hx
          · cases h1
        · intro t ht
          rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | h | ⟨v, ts, hG, hv, ht'⟩ | hS
          · rw [hb] at hb'
            cases hb'
          · exact absurd h (hnf t)
          · obtain ⟨x, rfl⟩ := givenRows_ready hG hv t ht'
            exact tInst_ready_le
          · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
      · refine cntB_supOnly hni (fun t ht => ?_) _
        rcases given_elem F hg ht with ⟨x', Ψ', hb', -⟩ | h | ⟨v, ts, hG, -⟩ | hS
        · rw [hb] at hb'
          cases hb'
        · exact absurd h (hnf t)
        · exact absurd (givenRows_ty hG) hrt
        · exact hS

/-- What a `given` passes on: its argument, or its fallback when no argument binds it. -/
theorem given_famStep {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (h : FamStep w ⟨Φ, .given l fb⟩ ρ) :
    (∃ x Ψ, Φ.instance.argument l = some (.pending x Ψ) ∧ ρ = ⟨Ψ, x⟩) ∨
      (∃ f, fb = some f ∧ Φ.instance.argument l = none ∧ ρ = ⟨Φ, f⟩) := by
  rcases famStep_cases h with ⟨-, hf⟩ | hf | ⟨l', x, he, rfl, hb, -⟩
  · simp only [Place.Flows] at hf
    obtain ⟨e, Ψ, hb, rfl⟩ := hf
    exact Or.inl ⟨e, Ψ, hb, rfl⟩
  · cases hf with
    | picked hx => simp [Expr.picksFrom?] at hx
  · simp only [Expr.given.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Or.inr ⟨x, rfl, hb, rfl⟩

/-- **A `given`**: its argument, or its fallback with the row `0`, or the rows it makes itself; its
own place and the families of its argument or of its fallback. -/
theorem cntOK_given (F : FamWorld w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) {K₀ Karg : Cnt} (N : Nat)
    (hF : ∀ f, fb = some f → CntOK w ⟨Φ, f⟩ K₀)
    (hA : ∀ x Ψ, Φ.instance.argument l = some (.pending x Ψ) → CntOK w ⟨Ψ, x⟩ Karg)
    (hN : ∀ n, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) → n ≤ N) :
    CntOK w ⟨Φ, .given l fb⟩ (givenC w.ctx.prog N Φ.instance.definition l fb K₀ Karg) := by
  have hB := cntB_given F hg N (fun f hf => (hF f hf).toCntB) (fun x Ψ h => (hA x Ψ h).toCntB) hN
  have hle : Karg.fa ≤ (givenSup w.ctx.prog N Φ.instance.definition l fb K₀ Karg).fa ∧
      Karg.fe ≤ (givenSup w.ctx.prog N Φ.instance.definition l fb K₀ Karg).fe ∧
      ∀ f, fb = some f → K₀.fa ≤ (givenSup w.ctx.prog N Φ.instance.definition l fb K₀ Karg).fa ∧
        K₀.fe ≤ (givenSup w.ctx.prog N Φ.instance.definition l fb K₀ Karg).fe := by
    refine ⟨?_, ?_, fun f hf => ?_⟩
    · simp only [givenSup, Cnt.sup]
      omega
    · simp only [givenSup, Cnt.sup]
      omega
    · subst hf
      simp only [givenSup, fbCnt, Cnt.sup, Cnt.add]
      omega
  refine ⟨hB, ?_, fun _ _ _ => le_max_right _ _, fun rec hR a ha => ?_, fun rec hR ρ hρ b hb => ?_⟩
  · intro ts out
    obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
    have ready (all : ∀ t ∈ ts, ∃ v, t = .ready v) :
        (ts.map (pendingVisits w)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,rfl⟩ := all t mem
      rfl
    generalize eq : Outcome.val (.list ts) = o at step
    cases step with
    | keys hx => rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> cases h
    | openReads => exact absurd eq.symm (raise_not_val _ _ _ _)
    | supplied hb hD hm hs hS =>
      cases hS with
      | shape => exact absurd eq.symm (raise_not_val _ _ _ _)
      | rows hT hN => cases eq; simp [pendingVisits]
    | step hs =>
      cases hs with
      | givenBound hb force =>
        cases force with
        | ready => obtain ⟨x,Ψ,h⟩ := good_argument hg hb; cases h
        | pending read =>
          subst o
          refine ((hA _ _ hb).visits _ (valid _ List.mem_cons_self _ read)).trans ?_
          simp [givenC,givenSup,Cnt.sup]
      | givenSupplied hb hd hm req supplied =>
        subst o
        rw [ready]; exact Nat.zero_le _
        rcases givenSupplied_lists (fb := fb) (w := w) hb hd hm req supplied
          (show (Value.list ts).asList? = some ts from rfl) with rows | scalar
        · exact givenRows_ready rows rfl
        · intro t ht; obtain ⟨v,eq,-⟩ := scalar t ht; exact ⟨v,eq⟩
      | givenFallback hb req read =>
        subst o
        refine ((hF _ rfl).visits _ (valid _ List.mem_cons_self _ read)).trans ?_
        simp only [givenC,givenSup,fbCnt,Cnt.add,Cnt.sup]; omega
      | givenPresent => exact absurd eq.symm (raise_not_val _ _ _ _)
  · cases hb' : Φ.instance.argument l with
    | some t =>
      obtain ⟨x, Ψ, rfl⟩ := good_argument hg hb'
      refine (fams_le (G := {y | y = ⟨Ψ, x⟩}) hR ha (fun ρ hρ => ?_)
        (fun f => famU_one ((hA x Ψ hb').fa rec hR))).mono (fun _ h => h)
        (Nat.add_le_add_right hle.1 1)
      rcases given_famStep hρ with ⟨x', Ψ', h', rfl⟩ | ⟨f, -, h', -⟩
      · rw [hb'] at h'
        cases h'
        rfl
      · rw [hb'] at h'
        cases h'
    | none =>
      cases fb with
      | none =>
        refine (fams_self hR ha fun ρ hρ => ?_).mono (fun _ h => h) (Nat.le_add_left 1 _)
        rcases given_famStep hρ with ⟨_, _, h', -⟩ | ⟨f, hf, -⟩
        · rw [hb'] at h'
          cases h'
        · cases hf
      | some f =>
        refine (fams_le (G := {y | y = ⟨Φ, f⟩}) hR ha (fun ρ hρ => ?_)
          (fun g => famU_one ((hF f rfl).fa rec hR))).mono (fun _ h => h)
          (Nat.add_le_add_right (hle.2.2 f rfl).1 1)
        rcases given_famStep hρ with ⟨x', Ψ', h', -⟩ | ⟨f', hf', -, rfl⟩
        · rw [hb'] at h'
          cases h'
        · cases hf'
          rfl
  · rcases given_elem F hg hρ with ⟨x, Ψ, hb', h⟩ | ⟨f, hf, -, -, h⟩ | ⟨v, ts, hG, hv, ht'⟩ |
        ⟨x, h1, -⟩
    · exact ((hA x Ψ hb').fe rec hR ρ h b hb).mono (fun _ h => h) hle.2.1
    · exact ((hF f hf).fe rec hR ρ h b hb).mono (fun _ h => h) (hle.2.2 f hf).2
    · obtain ⟨x, hx⟩ := givenRows_ready hG hv _ ht'
      cases hx
    · cases h1

end Lemma.Link.RoomCount.CntS
