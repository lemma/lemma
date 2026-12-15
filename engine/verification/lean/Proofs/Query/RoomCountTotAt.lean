module
public import Proofs.Query.RoomCountTot

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-15): **the length rules of the expressions
at one place of a world, for any memo that holds the one outcome of every good place with no
`present` source of the frame** (`PinAt`).

`RoomCountTot` proves the local fields of `TotG` for `tMemo`, whose values are those of one world at
the lifts `liftF`. The memo of `must` (`RoomCountMustLift`) holds values of two worlds (the accepting
world, and the widening world at places that change in the accepting one) at another lift. The
argument of each field is about one place and one world: a good place with no `present` source and a
value runs its rule over reads of good places with no `present` source of the same frame
(`step_run`), so the length rule holds for any memo that holds their outcomes at the lifted frame
(`PinAt`). These are the proofs of `RoomCountTot` with that premise in place of `tMemo_pinned`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.QueryTwo
  Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits}

/-- **The memo `Mt` holds, at the frame `Φ'`, the one outcome of every good place of the frame `Φ`
with no `present` source.** -/
def PinAt (w : World) (A : Annotations) (Mt : Memo) (Φ Φ' : Frame) : Prop :=
  ∀ (y : Expr) (o : Outcome), GoodP w A ⟨Φ, y⟩ → ¬ MayBePresent w ⟨Φ, y⟩ → MayOut w ⟨Φ, y⟩ o →
    Mt ⟨Φ', y⟩ = some o

theorem lenOf_runAt {M Mt : Memo} (hR : RunOK w A M) {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (x : Expr) : lenOf (M ⟨Φ, x⟩) ≤ lenOf (Mt ⟨Φ', x⟩) := by
  rcases hM : M ⟨Φ, x⟩ with _ | o
  · simp [lenOf]
  · cases o with
    | violation S hS => simp [lenOf]
    | val y =>
      have h1 := hR.1 _ _ hM
      rw [hP _ _ h1.1 (hR.2 _ _ hM) h1.2]

theorem len_runAt {M Mt : Memo} (hR : RunOK w A M) {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    {x : Expr} {y : Value} {ys : List Thunk} (hM : M ⟨Φ, x⟩ = some (.val y))
    (hy : y.asList? = some ys) : ys.length ≤ lenOf (Mt ⟨Φ', x⟩) := by
  have := lenOf_runAt hR hP x
  rwa [hM, lenOf_asList hy] at this

/-- A value of a place with no `present` source is one its rule gives. -/
theorem valStep {π : Place} {v : Value} (hnp : ¬ MayBePresent w π) (ho : MayOut w π (.val v)) :
    ∃ M rs, AStep w M π rs (.val v) ∧ ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o' := by
  rcases classify ho with hp | hA
  · exact absurd hp hnp
  · exact hA

theorem tot_append_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (x y : Expr) {v : Value} (hg : GoodP w A ⟨Φ, .append x y⟩) (hnp : ¬ MayBePresent w ⟨Φ, .append x y⟩)
    (ho : MayOut w ⟨Φ, .append x y⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', x⟩) + lenOf (Mt ⟨Φ', y⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | append h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      match vs, hvs with
      | [v₁, v₂], hvs =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Outcome.val.injEq] at hf
        obtain ⟨xs, hxs, ys, hys, rfl⟩ := hf
        have a1 := len_runAt hR hP h1 hxs
        have a2 := len_runAt hR hP h2 hys
        simp only [lenOf_asList (v := .list (xs ++ ys)) (ts := xs ++ ys) rfl, List.length_append]
        omega
      | [], hvs => simp at hvs
      | [_], hvs => simp at hvs
      | _ :: _ :: _ :: _, hvs => simp at hvs
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_map_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (l b : Expr) {v : Value} (hg : GoodP w A ⟨Φ, .map l b⟩) (hnp : ¬ MayBePresent w ⟨Φ, .map l b⟩)
    (ho : MayOut w ⟨Φ, .map l b⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', l⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | map hl hv =>
      have := len_runAt hR hP hl hv
      simpa [lenOf_asList (v := .list _) (ts := _) rfl] using this
    | mapNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_filter_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (l b : Expr) {v : Value} (hg : GoodP w A ⟨Φ, .filter l b⟩) (hnp : ¬ MayBePresent w ⟨Φ, .filter l b⟩)
    (ho : MayOut w ⟨Φ, .filter l b⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', l⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @filter _ _ _ ts os _ v0 hl hv h ho =>
      obtain ⟨vs, -, hf⟩ := strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      have := len_runAt hR hP hl hv
      have h2 := keep_length_le ts vs
      simp only [lenOf_asList (v := .list _) (ts := _) rfl]
      omega
    | filterNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_sort_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (l b : Expr) (dir : Direction) {v : Value} (hg : GoodP w A ⟨Φ, .sort l b dir⟩) (hnp : ¬ MayBePresent w ⟨Φ, .sort l b dir⟩)
    (ho : MayOut w ⟨Φ, .sort l b dir⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', l⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @sort _ _ _ _ ts os _ v0 hl hv h ho =>
      obtain ⟨vs, -, hf⟩ := strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      have := len_runAt hR hP hl hv
      have h2 := sortThunks_length_le (dir == .desc) ts vs
      simp only [lenOf_asList (v := .list _) (ts := _) rfl]
      omega
    | sortNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_top_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (l n : Expr) {v : Value} (hg : GoodP w A ⟨Φ, .top l n⟩) (hnp : ¬ MayBePresent w ⟨Φ, .top l n⟩)
    (ho : MayOut w ⟨Φ, .top l n⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', l⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | top h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      match vs, hvs with
      | [v₁, v₂], hvs =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        cases v₂ <;> simp only [topOut, reduceCtorEq] at hf
        rename_i q
        simp only [Option.map_eq_some_iff] at hf
        obtain ⟨ts, hts, hw⟩ := hf
        split at hw
        · simp only [Outcome.val.injEq] at hw
          subst hw
          have := len_runAt hR hP h1 hts
          simp only [lenOf_asList (v := .list _) (ts := _) rfl, List.length_take]
          omega
        · simp [Ctx.raise] at hw
      | [], hvs => simp at hvs
      | [_], hvs => simp at hvs
      | _ :: _ :: _ :: _, hvs => simp at hvs
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_index_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (l : Expr) {v : Value} (hg : GoodP w A ⟨Φ, .index l⟩) (hnp : ¬ MayBePresent w ⟨Φ, .index l⟩)
    (ho : MayOut w ⟨Φ, .index l⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', l⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  have hA0 := hA
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @index _ _ ts _ os _ v0 hl hv h ho =>
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      have hlen := len_runAt hR hP hl hv
      have := keyed_len hf (keys_parse h vs hvs vs.length (le_refl _))
      omega
    | indexNone hl hn => exact absurd rfl (hn v)
  | keys hx hl hv h ho =>
    rcases hx with ⟨h1, -⟩ | ⟨h1, hb⟩
    · cases h1
    cases h1
    subst hb
    have hgl := (W.fam.ranked.operand hg (Or.inr (Or.inr (Or.inr rfl)))).1
    have hnl : ¬ MayBePresent w ⟨Φ, l⟩ := fun hp =>
      hnp ((family_unobserved W.fam).keys Φ _ l (Or.inr rfl) hp _ _ _ hA0 hr).1
    rw [hP _ _ hgl hnl hl, lenOf_asList hv]
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    exact keyed_len hf (keysW_parse _ h vs hvs vs.length (le_refl _))

theorem tot_choose_at (W : ChWorld w A L) {Mt : Memo} {Φ Φ' : Frame} (hP : PinAt w A Mt Φ Φ')
    (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) {v : Value} (hg : GoodP w A ⟨Φ, .choose d bs ty⟩) (hnp : ¬ MayBePresent w ⟨Φ, .choose d bs ty⟩)
    (ho : MayOut w ⟨Φ, .choose d bs ty⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ', d⟩) + (bs.map fun b => lenOf (Mt ⟨Φ', b.2⟩)).sum := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | choose h =>
      have h1 := chooses_len h
      rw [List.map_reverse, List.sum_reverse] at h1
      refine h1.trans (Nat.add_le_add (lenOf_runAt hR hP _) ?_)
      exact list_sum_le _ _ _ fun b _ => lenOf_runAt hR hP _
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_member_at (W : ChWorld w A L) {Mt : Memo} {Φ : Frame} (l : Nat) (D : Definition)
    (m : MemberDecl) (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (hml : D.member l = some m)
    (hPm : PinAt w A Mt (Φ.instance.frame l) (Φ.instance.frame l)) {v : Value}
    (hg : GoodP w A ⟨Φ, .name l⟩) (hnp : ¬ MayBePresent w ⟨Φ, .name l⟩)
    (ho : MayOut w ⟨Φ, .name l⟩ (.val v)) :
    lenOf (some (.val v)) ≤ lenOf (Mt ⟨Φ.instance.frame l, m.expr⟩) := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | «name» hD' hm' h =>
      rw [hD] at hD'
      cases hD'
      rw [hml] at hm'
      cases hm'
      have := lenOf_runAt hR hPm m.expr
      rwa [h] at this
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_memberNone_at {Φ : Frame} (l : Nat) (D : Definition)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hml : D.member l = none)
    {v : Value} (hnp : ¬ MayBePresent w ⟨Φ, .name l⟩) (ho : MayOut w ⟨Φ, .name l⟩ (.val v)) :
    False := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  cases hA with
  | step hs he hc hd =>
    cases hs with
    | «name» hD' hm' h =>
      rw [hD] at hD'
      cases hD'
      rw [hml] at hm'
      cases hm'
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- The elements of the value of a thunk, its place read at its lift `lf` in `Mt`. -/
noncomputable def lenThunkG (Mt : Memo) (lf : Frame → Frame) : Thunk → Nat
  | .ready v => lenOf (some (.val v))
  | .pending e Ψ => lenOf (Mt ⟨lf Ψ, e⟩)

/-- **The lengths of the arguments** for the memo `Mt` and the lift `lf`. -/
noncomputable def aLenG (Mt : Memo) (lf : Frame → Frame) (i : Instance) (l : Nat) : Nat :=
  match i.argument l with
  | some t => lenThunkG Mt lf t
  | none => 0

theorem tot_given_at (W : ChWorld w A L) {Mt : Memo} {lf : Frame → Frame} {Φ Φ' : Frame}
    (hP : PinAt w A Mt Φ Φ') (l : Nat) (fb : Option Expr) (T : Ty)
    (hT : w.ctx.prog.memberTy Φ.instance.definition l = some T) (hseq : T.IsSeq)
    (hPa : ∀ e Ψ, Φ.instance.argument l = some (.pending e Ψ) → GoodP w A ⟨Ψ, e⟩ →
      PinAt w A Mt Ψ (lf Ψ)) {v : Value}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hnp : ¬ MayBePresent w ⟨Φ, .given l fb⟩)
    (ho : MayOut w ⟨Φ, .given l fb⟩ (.val v)) :
    lenOf (some (.val v)) ≤
      aLenG Mt lf Φ.instance l + fbLen Mt Φ' fb + suppLen w.ctx Φ.instance l := by
  obtain ⟨M, rs, hA, hr⟩ := valStep hnp ho
  have hsupp : ∀ {D : Definition} {m : MemberDecl} {rv : ReqVal} {rr : List Place} {M0 : Memo},
      w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
      w.ctx.req (Φ.instance.path ++ [.label l]) = some rv →
      ReadsSup w.ctx M0 Φ Φ.instance l m.ty m.ty rv rr (.val v) →
      lenOf (some (.val v)) ≤ suppLen w.ctx Φ.instance l := by
    intro D m rv rr M0 hD hm' hr' h
    have hTm : T = m.ty := by
      unfold Program.memberTy at hT
      rw [hD] at hT
      simp only [Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
      exact hT.symm
    have := readsSup_len h (hTm ▸ hseq)
    have h2 : suppLen w.ctx Φ.instance l = rv.weight := by
      unfold suppLen; rw [hr']; rfl
    omega
  cases hA with
  | step hs he hc hd =>
    by_cases hsp : Special w.ctx M ⟨Φ, .given l fb⟩
    · obtain (⟨es, h | h⟩ | ⟨l', b', v', h | h, -⟩ | ⟨l', fb', rv, h, hb, hreq⟩) := hsp <;>
        cases h
      generalize hov : Outcome.val v = o at hs
      cases hs with
      | givenBound hb' _ => simp only at hb; rw [hb] at hb'; cases hb'
      | givenSupplied _ hD hm' hr' h =>
        subst hov
        have := hsupp hD hm' hr' h
        omega
      | givenFallback _ hr' _ => simp only at hreq; rw [hreq] at hr'; cases hr'
      | givenPresent _ hr' => simp only at hreq; rw [hreq] at hr'; cases hr'
    · obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr hsp
      generalize hov : Outcome.val v = o at h'
      cases h' with
      | givenBound hb h =>
        have h1 : lenOf (some o) ≤ aLenG Mt lf Φ.instance l := by
          unfold aLenG
          rw [hb]
          cases h with
          | ready => simp [lenThunkG]
          | @pending e Ψ _ h =>
            simp only [lenThunkG]
            have hgΨ := (hR.1 _ _ h).1
            have := lenOf_runAt hR (hPa e Ψ hb hgΨ) e
            rwa [h] at this
        subst hov
        omega
      | givenSupplied _ hD hm' hr' h =>
        subst hov
        have := hsupp hD hm' hr' h
        omega
      | @givenFallback _ _ e _ hb hr' h =>
        subst hov
        have := lenOf_runAt hR hP e
        rw [h] at this
        simp only [fbLen]
        omega
      | givenPresent _ _ => exact absurd hov raise_ne_val
  | supplied hb hD hm hs _ =>
    exact absurd (present_of fun _ hv => MayOut.opened hb hD hm hs hv) hnp
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

end Lemma.Link.RoomCount
