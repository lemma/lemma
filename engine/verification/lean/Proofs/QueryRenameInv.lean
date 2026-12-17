module
public import Proofs.ApplicationFirst
public import Proofs.QueryRenameClass
public import Proofs.QueryRank
public import Proofs.QueryWorldTS
public import Proofs.QueryStepFacts
public import Proofs.QueryBasic

/-! What `AInstanceAt` finds, inverted: an application is the instance
that the rule of its place makes (`mayOut_apply`); a row of a list that reading a unit along a path
reads is a row with no arguments that the request gives or the row at the position `0`
(`given_elem`); so every instance on the way to a key holds only prefixes of the key, and so do the
places read to find it (`aInst_closed`), and a renaming that fixes those prefixes fixes all of them
(`oP_fix`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-! ## What a renaming fixes -/

section Fix

variable {fk : Key → Key} {K : Key → Prop}

mutual

theorem oV_fix (hf : ∀ k, K k → fk k = k) : ∀ {v : Value}, oV K v → rV fk v = v
  | .bool _, _ => rfl
  | .num _, _ => rfl
  | .radical _ _, _ => rfl
  | .amt _ _, _ => rfl
  | .text _, _ => rfl
  | .range _ _, h => by simp only [rV]; rw [oV_fix hf h.1, oV_fix hf h.2]
  | .list _, h => by simp only [rV]; rw [oTs_fix hf h]
  | .inst _, h => by simp only [rV]; rw [oI_fix hf h]
  | .keyed _, h => by simp only [rV]; rw [oRows_fix hf h.1]

theorem oT_fix (hf : ∀ k, K k → fk k = k) : ∀ {t : Thunk}, oT K t → rT fk t = t
  | .ready _, h => by simp only [rT]; rw [oV_fix hf h]
  | .pending _ _, h => by simp only [rT]; rw [oF_fix hf h]

theorem oI_fix (hf : ∀ k, K k → fk k = k) : ∀ {i : Instance}, oI K i → rI fk i = i
  | .mk _ p _, h => by simp only [rI]; rw [hf p h.1, oArgs_fix hf h.2]

theorem oF_fix (hf : ∀ k, K k → fk k = k) : ∀ {Φ : Frame}, oF K Φ → rF fk Φ = Φ
  | .mk _ _ _, h => by simp only [rF]; rw [oI_fix hf h.1, oBs_fix hf h.2]

theorem oTs_fix (hf : ∀ k, K k → fk k = k) : ∀ {ts : List Thunk}, oTs K ts → rTs fk ts = ts
  | [], _ => rfl
  | _ :: _, h => by simp only [rTs]; rw [oT_fix hf h.1, oTs_fix hf h.2]

theorem oArgs_fix (hf : ∀ k, K k → fk k = k) : ∀ {xs : List (Nat × Thunk)}, oArgs K xs →
    rArgs fk xs = xs
  | [], _ => rfl
  | _ :: _, h => by simp only [rArgs]; rw [oT_fix hf h.1, oArgs_fix hf h.2]

theorem oBs_fix (hf : ∀ k, K k → fk k = k) : ∀ {bs : List ((Thunk × Nat) × Expr)}, oBs K bs →
    rBs fk bs = bs
  | [], _ => rfl
  | _ :: _, h => by simp only [rBs]; rw [oT_fix hf h.1, oBs_fix hf h.2]

theorem oRows_fix (hf : ∀ k, K k → fk k = k) : ∀ {rows : List (Instance × List Value)},
    oRows K rows → rRows fk rows = rows
  | [], _ => rfl
  | _ :: _, h => by simp only [rRows]; rw [oI_fix hf h.1.1, oVs_fix hf h.1.2, oRows_fix hf h.2]

theorem oVs_fix (hf : ∀ k, K k → fk k = k) : ∀ {vs : List Value}, oVs K vs → rVs fk vs = vs
  | [], _ => rfl
  | _ :: _, h => by simp only [rVs]; rw [oV_fix hf h.1, oVs_fix hf h.2]

end

theorem oP_fix (hf : ∀ k, K k → fk k = k) {π : Place} (h : oP K π) : rP fk π = π := by
  cases π with
  | mk Φ e => simp only [rP]; rw [oF_fix hf h]

theorem oI_mono {K' : Key → Prop} (hKK : ∀ k, K k → K' k) {i : Instance} (h : oI K i) :
    oI K' i := by
  have := oI_rI (fk := id) hKK h
  rwa [oI_fix (fk := id) (fun _ _ => rfl) h] at this

theorem oF_mono {K' : Key → Prop} (hKK : ∀ k, K k → K' k) {Φ : Frame} (h : oF K Φ) :
    oF K' Φ := by
  have := oF_rF (fk := id) hKK h
  rwa [oF_fix (fk := id) (fun _ _ => rfl) h] at this

end Fix

/-! ## Nothing of a region -/

theorem oI_false (i : Instance) : ¬ oI (fun _ => False) i := by
  cases i with
  | mk d p args => simp

theorem oF_false (Φ : Frame) : ¬ oF (fun _ => False) Φ := by
  cases Φ with
  | mk i bs ow => intro h; exact oI_false i h.1

theorem not_rigid_inst (j : Instance) : ¬ (Value.inst j).Rigid := by
  intro h
  cases h with
  | scalar h => exact h rfl

/-! ## An application -/

/-- The application with a name in a definition, in the evidence of a plan, is an application of
that name. -/
theorem evidence_apply {c : Ctx} {d n : Nat} {l : Option Nat} {e : Expr}
    (h : c.evidence.application d n = some (l, e)) : ∃ f args, e = .apply f n args := by
  change c.prog.application c.ann d n = some (l, e) at h
  exact (Program.application_apply h).2

/-- **An instance that an application may be is the one its rule makes.** -/
theorem mayOut_apply {w : World} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} {j : Instance}
    (h : MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst j))) :
    j = .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)) := by
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs
      rfl
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | free _ _ hv => exact (not_rigid_inst _ (hv _ rfl)).elim
  | split _ _ _ hv => exact (not_rigid_inst _ (hv _ rfl)).elim
  | unknown _ hv => exact (not_rigid_inst _ (hv _ rfl)).elim
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact (not_rigid_inst _ (hv _ rfl)).elim
  | changing _ _ hv => exact (not_rigid_inst _ (hv _ rfl)).elim

/-! ## A supplied value -/

section Supplied

variable (K : Key → Prop)

theorem oO_suppliedOut {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : oO K o := by
  unfold suppliedOut at h
  split at h
  · split at h
    · exact symbolicAmount_elim h (oO_violation K) (by intros; simp [oO_val, oV])
        (by intros; simp [oO_val, oV])
    · contradiction
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [oO_val, oV]
    · simp only [Option.some.injEq] at h; subst h; exact oO_raise K _ _ _
  · simp at h

mutual

/-- What a supplied value gives holds no instance, but for the rows of a list of rows. -/
theorem readsSup_flat {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o) :
    oO K o ∨ ∃ n E, rv = .rows n ∧ T = .list E :=
  match h with
  | .wrong _ => Or.inl (oO_raise K _ _ _)
  | .bool => Or.inl ((oO_val K).2 trivial)
  | .num _ => Or.inl ((oO_val K).2 trivial)
  | .text _ => Or.inl ((oO_val K).2 trivial)
  | .amount _ _ _ ho => Or.inl (oO_strict K ho fun _ _ _ h => oO_suppliedOut K h)
  | .ratio _ ho => by
    left
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hr' := oO_primOut K hr
    cases r with
    | violation S hS => exact oO_violation K S hS
    | val v =>
      cases v with
      | num q => exact (oO_val K).2 trivial
      | _ => exact hr'
  | .range _ ha hb ho =>
    have ha0 := readsSup_flat ha
    have hb0 := readsSup_flat hb
    by
    left
    have ha' := ha0.resolve_right fun ⟨_, _, _, hT⟩ => by cases hT
    have hb' := hb0.resolve_right fun ⟨_, _, _, hT⟩ => by cases hT
    refine oO_strict' K (fun x hx => ?_) ho fun vs hvs o' ho' => oO_rangeOut K hvs ho'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha'
    · exact hb'
  | .list _ hi ho =>
    have hi0 := readsItems_flat hi
    by
    left
    refine oO_strict' K hi0 ho fun vs hvs o' ho' => ?_
    simp only [Option.some.injEq] at ho'
    subst ho'
    rw [oO_val, oV_list]
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact (oT_ready K v).2 (hvs v hv)
  | .rowsInst _ => Or.inr ⟨_, _, rfl, rfl⟩
  | .rowsRow => Or.inr ⟨_, _, rfl, rfl⟩
termination_by structural h

theorem readsItems_flat {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os) : ∀ o ∈ os, oO K o :=
  match h with
  | .nil => fun _ ho => by simp at ho
  | .cons hx hr =>
    have hx0 := readsSup_flat hx
    have hr0 := readsItems_flat hr
    fun o ho => by
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact hx0.resolve_right fun ⟨_, _, _, hT⟩ => by cases hT
    · exact hr0 o ho
termination_by structural h

end

end Supplied

/-- A list value of a `given` that no argument binds: holds no instance, or holds rows with no
arguments of the list of the `given`, the row at the position `0` only when the `given` may still
change. -/
def RowVal (w : World) (Φ : Frame) (l : Nat) (v : Value) : Prop :=
  oV (fun _ => False) v ∨ ∃ ts, v = .list ts ∧
    ∀ t ∈ ts, ∃ d j, t = .ready (.inst (.mk d (Φ.instance.path ++ [.label l, .position j]) [])) ∧
      (j = 0 → ∃ T, w.Unsettled Φ l T)

theorem readsSup_rowVal {w : World} {c : Ctx} {M : Memo} {Φ : Frame} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rr : List Place} {v : Value} (h : ReadsSup c M Φ Φ.instance l Tm T rv rr (.val v)) :
    RowVal w Φ l v := by
  rcases readsSup_flat (fun _ => False) h with hf | ⟨n, E, rfl, rfl⟩
  · exact Or.inl ((oO_val _).1 hf)
  · cases h with
    | rowsInst _ =>
      refine Or.inr ⟨_, rfl, fun t ht => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, j + 1, rfl, fun h => absurd h (Nat.succ_ne_zero _)⟩
    | rowsRow =>
      refine Or.inr ⟨_, rfl, fun t ht => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, j + 1, rfl, fun h => absurd h (Nat.succ_ne_zero _)⟩

/-- **A list that a `given` that no argument binds may be, with no fallback or with a key that
the request gives, holds no instance or rows with no arguments of its list.** -/
theorem given_list {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {v : Value}
    (h : MayOut w ⟨Φ, .given l fb⟩ (.val v)) (hb : Φ.instance.argument l = none)
    (hfb : fb = none ∨ w.ctx.req (Φ.instance.path ++ [.label l]) ≠ none) : RowVal w Φ l v := by
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenSupplied _ _ _ _ hR => exact readsSup_rowVal hR
      | givenFallback _ hr _ =>
        rcases hfb with h | h
        · cases h
        · exact (h hr).elim
    | supplied _ _ _ hs ho =>
      cases ho with
      | @rows dd _ _ =>
        refine Or.inr ⟨_, rfl, fun t ht => ?_⟩
        simp only [List.mem_singleton] at ht
        subst ht
        exact ⟨dd, 0, by simp [Frame.keyOf], fun _ => ⟨_, hs⟩⟩
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | free _ _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))
  | split _ _ _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))
  | opened _ _ _ _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))
  | unknown _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))
  | changing _ _ hv => exact Or.inl (rigid_oV _ (hv _ rfl))

/-- **An element of such a `given`.** -/
theorem given_elem {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {t : Thunk}
    (h : ElemFrom w ⟨Φ, .given l fb⟩ t) (hb : Φ.instance.argument l = none)
    (hfb : fb = none ∨ w.ctx.req (Φ.instance.path ++ [.label l]) ≠ none) :
    oT (fun _ => False) t ∨
      ∃ d j, t = .ready (.inst (.mk d (Φ.instance.path ++ [.label l, .position j]) [])) ∧
        (j = 0 → ∃ T, w.Unsettled Φ l T) := by
  cases h with
  | list hm hv ht =>
    rcases given_list hm hb hfb with hf | ⟨ts, rfl, hts⟩
    · exact Or.inl (oV_asList _ hf hv _ ht)
    · simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      exact Or.inr (hts _ ht)
  | pass _ hf _ =>
    simp only [Place.Flows, hb] at hf
    obtain ⟨_, _, h, _⟩ := hf
    cases h
  | picked hx => simp [Expr.picksFrom?] at hx
  | fallback _ hr _ _ =>
    rcases hfb with h | h
    · cases h
    · exact (h (by simpa [Frame.keyOf] using hr)).elim

/-- Forcing such an element to an instance. -/
theorem force_row {w : World} {p : Key} {l : Nat} {t : Thunk} {r : Instance} {Q : Nat → Prop}
    (ht : oT (fun _ => False) t ∨
      ∃ d j, t = .ready (.inst (.mk d (p ++ [.label l, .position j]) [])) ∧ Q j)
    (hf : ForceOut w t (.val (.inst r))) :
    t = .ready (.inst r) ∧ ∃ d j, r = .mk d (p ++ [.label l, .position j]) [] ∧ Q j := by
  rcases ht with ht | ⟨d, j, rfl, hq⟩
  · cases hf with
    | ready => exact (oI_false r ((oV_inst _ r).1 ((oT_ready _ _).1 ht))).elim
    | pending _ => exact (oF_false _ ((oT_pending _ _ _).1 ht)).elim
  · cases hf
    exact ⟨rfl, d, j, rfl, hq⟩

/-! ## The way to a key -/

/-- The keys that are prefixes of a key. -/
def Pre (p : Key) (k : Key) : Prop := k <+: p

theorem pre_mono {p : Key} (x : Key) : ∀ k, Pre p k → Pre (p ++ x) k :=
  fun _ h => h.trans (List.prefix_append _ _)

/-- The keys that are prefixes of a key, and shorter. -/
def SPre (p : Key) (k : Key) : Prop := k <+: p ∧ k.length < p.length

theorem spre_mono {p : Key} (x : Key) : ∀ k, SPre p k → SPre (p ++ x) k :=
  fun _ h => ⟨h.1.trans (List.prefix_append _ _), by have := h.2; simp; omega⟩

theorem pre_spre {p : Key} {x : Key} (hx : x ≠ []) : ∀ k, Pre p k → SPre (p ++ x) k :=
  fun _ h => ⟨h.trans (List.prefix_append _ _), by
    have := h.length_le
    have : 0 < x.length := List.length_pos_iff.mpr hx
    simp; omega⟩

section Way

variable {w : World} {A : Annotations} {L : Limits}

open QueryDepthW.Rank in
/-- The member that reading a unit along a path reads is a `given` with no fallback, or one whose
key the request gives. -/
theorem rowsRead_given (H : QueryDepthW.TS.Hyp w A L) {p : Key} {i : Instance} {rs : List Place} {l : Nat}
    {D : Definition} {m : MemberDecl} (hi : AInstanceAt w p i rs)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) :
    ∃ fb, m.expr = .given l fb ∧ (fb = none ∨ w.ctx.req (i.path ++ [.label l]) ≠ none) := by
  rcases hr.2 with ⟨n, hn⟩ | hg
  · have hne : w.ctx.req (i.path ++ [.label l]) ≠ none := by rw [hn]; simp
    have h0 := QuerySimGiven.no_zero_of_req ⟨_, H.setup.intake⟩ hne
    obtain ⟨p', l', d', D', m', hkp, hs, hD', hm', hg', -⟩ := H.setup.intake.1 _ hne
    obtain ⟨rfl, hl⟩ := List.append_inj' hkp rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    have hpi := hi.path_eq
    have h0' : Segment.position 0 ∉ i.path := fun h => h0 (List.mem_append_left _ h)
    have hI := aInstR H hi i.path d' (by rw [← hpi]; exact Key.matches_self h0') hs
    rw [hI.2.1, hD'] at hD
    cases hD
    rw [hm'] at hm
    cases hm
    obtain ⟨fb, hfb⟩ := RKP.member_given H hD' hm' hg'
    exact ⟨fb, hfb, Or.inr hne⟩
  · exact ⟨none, hg, Or.inl rfl⟩

/-- **Every instance on the way to a key, and every place read to find it, holds only prefixes of
the key; a row has no arguments.** -/
theorem aInst_closed (H : QueryDepthW.TS.Hyp w A L) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) :
    oI (Pre p) i ∧ (∀ ρ ∈ rs, oP (SPre p) ρ) ∧
      ∀ q l k, p = q ++ [.label l, .position k] → i.arguments = [] :=
  match h with
  | .root => ⟨by simp [Pre], by simp, fun _ _ _ _ => rfl⟩
  | @AInstanceAt.app _ p i j n l e rs hi he hm hp => by
    have ih := aInst_closed H hi
    obtain ⟨f, args, rfl⟩ := evidence_apply he
    have hj := mayOut_apply hm
    refine ⟨?_, ?_, ?_⟩
    · have hpath : Pre (p ++ [.application n]) j.path := by rw [hp]; exact List.prefix_refl _
      rw [hj] at hpath ⊢
      refine (oI_mk _ _ _ _).2 ⟨hpath, fun a ha => ?_⟩
      · obtain ⟨a0, -, rfl⟩ := List.mem_map.mp ha
        exact (oT_pending _ _ _).2
          (oF_mono (pre_mono _) (oI_frameOf _ ih.1 l))
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact oF_mono (spre_mono _) (ih.2.1 ρ hρ)
      · simp only [List.mem_singleton] at hρ
        subst hρ
        exact oF_mono (pre_spre (by simp)) (oI_frameOf _ ih.1 l)
    · intro q l' k hq
      have := congrArg List.getLast? hq
      simp at this
  | @AInstanceAt.row _ p i r l k D m t rs hi hD hmm hr ht hf hp => by
    have ih := aInst_closed H hi
    obtain ⟨fb, he, hfb⟩ := rowsRead_given H hi hD hmm hr
    rw [he] at ht
    obtain ⟨rfl, d, j, rfl, -⟩ := force_row (given_elem ht hr.1 hfb) hf
    refine ⟨?_, ?_, fun _ _ _ _ => rfl⟩
    · refine (oI_mk _ _ _ _).2 ⟨?_, by simp⟩
      change Pre _ (Instance.path (.mk d _ []))
      rw [hp]
      exact List.prefix_refl _
    · intro ρ hρ
      simp only [Thunk.reads, List.append_nil] at hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact oF_mono (spre_mono _) (ih.2.1 ρ hρ)
      · simp only [List.mem_singleton] at hρ
        subst hρ
        exact oF_mono (pre_spre (by simp)) (oI_frame _ ih.1 l)
termination_by structural h

end Way

end Ren

end Lemma.Ir
