module
public import Proofs.QueryBasic
public import Proofs.QueryStepFacts
public import Proofs.QueryOwner
public import Proofs.FramesSited
public import Proofs.PlacedLaw
public import Proofs.QueryFix

/-! Pinning (L2): a place whose outcome in an answer of an accepted request holds no `present` source
has that outcome as its only outcome in the world of the requests that widen the request
(`Ctx.widening`), and it may have no `present` source there.

The rule of the place keeps what its outcome owes for every outcome its reads may have, as those
reads are pinned too (`Step.ob`); a `given` whose value may still change has a `present` source in
the answer (a key the world may supply is unsupplied, a path through a row the request does not
make is the `present` of its list); and the other ways a place may be in the world need a `present`
source at the place, at its list, or the position `0`, which no place of the answer has. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## A supplied value that names a path through a row the request does not make -/

/-- A path through a row that the request does not give is not made. -/
theorem Ctx.PathPending.not_made {c : Ctx} {q : Key} (h : c.PathPending q) : ¬ c.PathMade q := by
  obtain ⟨q', l, j, rest, -, -, -, hq, -, hn, -⟩ := h
  intro hm
  obtain ⟨n, hr, -⟩ := hm q' l j rest hq
  rw [hn] at hr
  cases hr

theorem PathRead.hasPresent_of_pending {c : Ctx} {M : Memo} {q : Key} {o : Outcome}
    {rs : List Place} (h : PathRead c M q o rs) (hp : c.PathPending q) : o.HasPresent := by
  cases h with
  | inst _ hm => exact absurd hm hp.not_made
  | missing => exact Outcome.raise_present_hasPresent _ _

theorem PathsReadW.hasPresent_of_pending {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) {q : Key}
    (hq : q ∈ ks) (hp : c.PathPending q) : ∃ o ∈ os, o.HasPresent := by
  induction h with
  | nil => simp at hq
  | @read q' rest o os r rr _ hr _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨o, List.mem_cons_self, hr.hasPresent_of_pending hp⟩
    · obtain ⟨o', ho', hp'⟩ := ih hq
      exact ⟨o', List.mem_cons_of_mem _ ho', hp'⟩
  | @wrong q' rest os rr hw _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact absurd (Or.inr hp) hw
    · obtain ⟨o', ho', hp'⟩ := ih hq
      exact ⟨o', List.mem_cons_of_mem _ ho', hp'⟩

mutual

/-- A supplied value of the shape of its member that names a unit at a path through a row that the
request does not make reads the `present` of that list. -/
theorem ReadsSup.hasPresent_of_pending {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : Shape c i.definition l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) (hp : c.PathPending f.1) : o.HasPresent := by
  cases h with
  | wrong hn => exact absurd hs hn
  | bool => cases hf
  | num => cases hf
  | text => cases hf
  | amount _ hj _ ho =>
    cases hf with
    | amount hfm =>
      obtain ⟨x, hx, hxp⟩ := hj.hasPresent_of_pending (List.mem_map_of_mem hfm) hp
      exact strict_hasPresent ho (List.mem_append_left _ hx) hxp
  | ratio => cases hf
  | range _ ha hb ho =>
    cases hs with
    | range hsa hsb =>
      cases hf with
      | rangeLo hfa =>
        exact strict_hasPresent ho List.mem_cons_self (ReadsSup.hasPresent_of_pending ha hsa hfa hp)
      | rangeHi hfb =>
        exact strict_hasPresent ho (List.mem_cons_of_mem _ List.mem_cons_self)
          (ReadsSup.hasPresent_of_pending hb hsb hfb hp)
  | list _ hi ho =>
    cases hs with
    | list _ hsi =>
      cases hf with
      | item hx hfx =>
        obtain ⟨x, hxm, hxp⟩ := ReadsItems.hasPresent_of_pending hi hsi hx hfx hp
        exact strict_hasPresent ho hxm hxp
  | rowsInst => cases hf
  | rowsRow => cases hf

theorem ReadsItems.hasPresent_of_pending {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os)
    (hs : ∀ x ∈ items, Shape c i.definition l (.elem e) x) {x : ReqVal} (hx : x ∈ items)
    {f : Key × Nat × Nat × Int} (hf : x.Names f) (hp : c.PathPending f.1) :
    ∃ o ∈ os, o.HasPresent := by
  cases h with
  | nil => simp at hx
  | cons hx' hr =>
    rcases List.mem_cons.mp hx with rfl | hx2
    · exact ⟨_, List.mem_cons_self,
        ReadsSup.hasPresent_of_pending hx' (hs _ List.mem_cons_self) hf hp⟩
    · obtain ⟨o', ho', hp'⟩ := ReadsItems.hasPresent_of_pending hr
        (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hx2 hf hp
      exact ⟨o', List.mem_cons_of_mem _ ho', hp'⟩

end

/-! ## A `given` whose value may still change -/

/-- A `given` of an answer that the world of the requests that widen the request may yet supply, or
whose supplied value names a path through a row the request does not make, has a `present` source
in the answer. -/
theorem given_hasPresent {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) {i : Nat} {e : Entry}
    (he : es[i]? = some e) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : e.place = ⟨Φ, .given l fb⟩) (hb : Φ.instance.argument l = none)
    (hu : (c.widening A L).Supplies Φ l ∨ ∃ rv f D m, c.req (Φ.keyOf l) = some rv ∧
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      Shape c Φ.instance.definition l m.ty rv ∧ rv.Names f ∧ c.PathPending f.1) :
    e.outcome.HasPresent := by
  have hmem := List.mem_of_getElem? he
  have hstep := hA.2 i e he
  rw [hpl] at hstep
  revert hstep
  generalize e.reads = rs
  generalize e.outcome = o
  intro hstep
  rcases hu with ⟨k, hk, hn, hnf, -⟩ | ⟨rv, f, D, m, hr, hD, hm, hsh, hf, hp⟩
  · have hpath := entry_path hS hA hall hmem
    rw [hpl] at hpath
    have hkk := Key.eq_of_matches (Frame.keyOf_no_zero hpath) hk
    subst hkk
    obtain ⟨p, l', d, D2, m2, hkey, hsite, hD2, hm2, hexpr⟩ := hnf
    obtain ⟨rfl, hl'⟩ := List.append_inj' hkey (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    have hsd := framesSited' hS hA hall e hmem d (by rw [hpl]; exact hsite)
    obtain ⟨D, m, hD, hmm, hmexpr⟩ := given_member hS hA hall hmem hpl
    rw [hpl] at hsd
    have hdd : d = Φ.instance.definition := hsd
    rw [← hdd] at hD
    rw [hD] at hD2
    cases hD2
    rw [hmm] at hm2
    cases hm2
    rw [hexpr] at hmexpr
    cases hmexpr
    cases hstep with
    | givenBound hb' => rw [hb] at hb'; cases hb'
    | givenSupplied _ _ _ hr' => exact absurd hr' (by unfold Frame.keyOf at hn; rw [hn]; simp)
    | givenPresent => exact Outcome.raise_present_hasPresent _ _
  · cases hstep with
    | givenBound hb' => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD' hm' hr' hrs =>
      have hr2 : c.req (Φ.instance.path ++ [.label l]) = some rv := hr
      rw [hr2] at hr'
      cases hr'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact hrs.hasPresent_of_pending hsh hf hp
    | givenFallback _ hr' => exact absurd hr' (by unfold Frame.keyOf at hr; rw [hr]; simp)
    | givenPresent => exact Outcome.raise_present_hasPresent _ _

/-! ## Picks -/

/-- A pick reads its list first, and a `present` source of the list is one of the pick. -/
theorem Step.pick_reads {c : Ctx} {M : Memo} {Φ : Frame} {x l : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, x⟩ rs o) (hx : x.picksFrom? = some l) :
    ∃ ol, (⟨Φ, l⟩ : Place) ∈ rs ∧ M ⟨Φ, l⟩ = some ol ∧ (ol.HasPresent → o.HasPresent) := by
  have hval : ∀ v : Value, ¬ (Outcome.val v).HasPresent := by
    rintro v ⟨s, hs, -⟩
    simp [Outcome.sources] at hs
  cases x with
  | first l' =>
    simp only [Expr.picksFrom?, Option.some.injEq] at hx
    subst hx
    cases h with
    | first hl => exact ⟨_, List.mem_cons_self, hl, fun hp => absurd hp (hval _)⟩
    | firstEmpty hl => exact ⟨_, List.mem_cons_self, hl, fun hp => absurd hp (hval _)⟩
    | firstNone hl => exact ⟨_, List.mem_cons_self, hl, id⟩
  | last l' =>
    simp only [Expr.picksFrom?, Option.some.injEq] at hx
    subst hx
    cases h with
    | last hl => exact ⟨_, List.mem_cons_self, hl, fun hp => absurd hp (hval _)⟩
    | lastEmpty hl => exact ⟨_, List.mem_cons_self, hl, fun hp => absurd hp (hval _)⟩
    | lastNone hl => exact ⟨_, List.mem_cons_self, hl, id⟩
  | find l' cond =>
    simp only [Expr.picksFrom?, Option.some.injEq] at hx
    subst hx
    cases h with
    | find hl => exact ⟨_, List.mem_cons_self, hl, fun hp => absurd hp (hval _)⟩
    | findNone hl => exact ⟨_, List.mem_cons_self, hl, id⟩
  | lookup t ks =>
    simp only [Expr.picksFrom?, Option.some.injEq] at hx
    subst hx
    cases h with
    | lookup hg ho =>
      cases hg with
      | cons hm _ => exact ⟨_, List.mem_cons_self, hm, strict_hasPresent ho List.mem_cons_self⟩
  | _ => simp [Expr.picksFrom?] at hx

/-- `product` reads its list first, and a `present` source of the list is one of the product. -/
theorem Step.product_reads {c : Ctx} {M : Memo} {Φ : Frame} {l b : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, .product l b⟩ rs o) :
    ∃ ol, (⟨Φ, l⟩ : Place) ∈ rs ∧ M ⟨Φ, l⟩ = some ol ∧ (ol.HasPresent → o.HasPresent) := by
  cases h with
  | product hl =>
    refine ⟨_, List.mem_cons_self, hl, fun hp => ?_⟩
    obtain ⟨s, hs, -⟩ := hp
    simp [Outcome.sources] at hs
  | productNone hl => exact ⟨_, List.mem_cons_self, hl, id⟩

/-- A list operator reads its list first, and a `present` source of the list is one of the
operator. -/
theorem Step.bodyOp_reads {c : Ctx} {M : Memo} {Φ : Frame} {e l b : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, e⟩ rs o) (hb : e.bodyOp? = some (l, b)) :
    ∃ ol, (⟨Φ, l⟩ : Place) ∈ rs ∧ M ⟨Φ, l⟩ = some ol ∧ (ol.HasPresent → o.HasPresent) := by
  have hval : ∀ v : Value, ¬ (Outcome.val v).HasPresent := by
    rintro v ⟨s, hs, -⟩
    simp [Outcome.sources] at hs
  cases e <;> simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> cases h <;>
    first
    | exact ⟨_, List.mem_cons_self, by assumption, id⟩
    | exact ⟨_, List.mem_cons_self, by assumption, fun hp => absurd hp (hval _)⟩

/-! ## Pinning -/

theorem Frame.zero_mem_of_bound {Φ : Frame} {k : Nat} {t : Thunk} {op : Expr}
    (hk : Φ.bound[k]? = some ((t, 0), op)) : 0 ∈ Φ.positions := by
  have : Φ.positions[k]? = some 0 := by
    unfold Frame.positions
    rw [List.getElem?_map, hk]
    rfl
  exact List.mem_of_getElem? this

/-- A place with no position `0` in its frame, every way of whose rule gives `o0`, whose picks read
no list that may have a `present` source, and that is no `given` whose value may still change, may have no outcome but `o0` when `o0` has no `present` source: `free` needs a `present` source, and
`split` two different outcomes, both `o0` by induction. -/
theorem MayOut.eq_of {w : World} {π : Place} {o0 : Outcome} (hnp : ¬ o0.HasPresent)
    (hpos : 0 ∉ π.frame.positions)
    (hstep : ∀ M rs o, AStep w M π rs o → (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') →
      o = o0)
    (hpick : ∀ x l o₁, π.expr = x → (x.picksFrom? = some l ∨ ∃ b, x = .product l b) →
      MayOut w ⟨π.frame, l⟩ o₁ → ¬ o₁.HasPresent)
    (hopen : ∀ l fb D m, π.expr = .given l fb → π.frame.instance.argument l = none →
      w.ctx.prog.definitions[π.frame.instance.definition]? = some D → D.member l = some m →
      ¬ w.Unsettled π.frame l m.ty)
    (hchange : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    ∀ {π' : Place} {o : Outcome}, MayOut w π' o → π' = π → o = o0
  | _, _, .step h hr, rfl => hstep _ _ _ h hr
  | _, _, .free h₁ hp _, rfl =>
    absurd ((MayOut.eq_of hnp hpos hstep hpick hopen hchange h₁ rfl) ▸ hp) hnp
  | _, _, .split h₁ h₂ hne _, rfl =>
    absurd ((MayOut.eq_of hnp hpos hstep hpick hopen hchange h₁ rfl).trans
      (MayOut.eq_of hnp hpos hstep hpick hopen hchange h₂ rfl).symm) hne.1
  | _, _, .opened hb hD hm hs _, rfl => absurd hs (hopen _ _ _ _ rfl hb hD hm)
  | _, _, .unknown ⟨_, _, hk⟩ _, rfl => absurd (List.mem_of_getElem? hk) hpos
  | _, _, .element hk _ _, rfl => absurd (Frame.zero_mem_of_bound hk) hpos
  | _, _, .pick hx h₁ hp _ _, rfl => absurd hp (hpick _ _ _ rfl (Or.inl hx) h₁)
  | _, _, .pickFree hx h₁ hp _, rfl => absurd hp (hpick _ _ _ rfl (Or.inl hx) h₁)
  | _, _, .product h₁ hp _, rfl => absurd hp (hpick _ _ _ rfl (Or.inr ⟨_, rfl⟩) h₁)
  | _, _, .changing hb hc _, rfl => absurd hc (hchange _ _ hb)

/-! ## Rules that read a value through a value they read -/

section NonRel

variable {w : World} {A : Memo}

/-- A pinned read forced in the answer: what forcing the same thunk may give is the answer's. -/
theorem forces_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {t : Thunk} {rt : List Place} {o₀ : Outcome} (hF : Forces A t rt o₀) (hn : ¬ o₀.HasPresent)
    {x : Outcome} (hx : ForceOut w t x) : x = o₀ := by
  cases hF with
  | ready => cases hx; rfl
  | pending hA => cases hx with | pending hm => exact hpin _ _ _ hA hn hm

/-- A thunk forced in a memo whose reads may have their outcomes, against the answer. -/
theorem forcesM_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {M : Memo} {t : Thunk} {rt rt₀ : List Place} {o o₀ : Outcome} (hF₀ : Forces A t rt₀ o₀)
    (hn : ¬ o₀.HasPresent) (hF : Forces M t rt o)
    (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : o = o₀ := by
  cases hF₀ with
  | ready => cases hF; rfl
  | pending hA =>
    cases hF with
    | pending hM => exact hpin _ _ _ hA hn (hr _ (by simp) _ hM)

theorem gets_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {ps : List Place} {oks₀ : List Outcome} (hg : Gets A ps oks₀)
    (hn : ∀ x ∈ oks₀, ¬ x.HasPresent) {oks : List Outcome} (hl : oks.length = ps.length)
    (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → MayOut w p x) : oks = oks₀ := by
  induction hg generalizing oks with
  | nil => exact List.eq_nil_of_length_eq_zero hl
  | @cons π ps o os hA _ ih =>
    match oks, hl with
    | x :: xs, hl =>
      have h0 := hpin _ _ _ hA (hn o List.mem_cons_self) (hk 0 π x rfl rfl)
      have h1 := ih (fun y hy => hn y (List.mem_cons_of_mem _ hy)) (by simpa using hl)
        (fun n p y h1 h2 => hk (n + 1) p y h1 h2)
      rw [h0, h1]

theorem keysW_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, KeysW w ts rs os →
      ∀ {rs₀ : List Place} {os₀ : List Outcome}, Keys w.ctx A ts rs₀ os₀ →
      (∀ x ∈ os₀, ¬ x.HasPresent) → os = os₀
  | _, _, _, .nil, _, _, hK, _ => by cases hK; rfl
  | _, _, _, .cons hf hp hl hk hr, _, _, hK, hn => by
    cases hK with
    | cons hF hp₀ hg hr₀ =>
      have hj := forces_pin hpin hF (hn _ List.mem_cons_self) hf
      cases hj
      rw [hp] at hp₀
      cases hp₀
      have hok := gets_pin hpin hg
        (fun y hy => hn y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))) hl hk
      rw [hok, keysW_pin hpin hr hr₀
        (fun y hy => hn y (List.mem_cons_of_mem _ (List.mem_append_right _ hy)))]
    | none hF hnv hr₀ =>
      have hj := forces_pin hpin hF (hn _ List.mem_cons_self) hf
      exact absurd hj.symm (hnv _)
  | _, _, _, .none hf hnv hr, _, _, hK, hn => by
    cases hK with
    | cons hF hp₀ hg hr₀ =>
      have hj := forces_pin hpin hF (hn _ List.mem_cons_self) hf
      exact absurd hj (hnv _)
    | none hF _ hr₀ =>
      have hj := forces_pin hpin hF (hn _ List.mem_cons_self) hf
      rw [hj, keysW_pin hpin hr hr₀ (fun y hy => hn y (List.mem_cons_of_mem _ hy))]

theorem finds_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {op : Expr} {Φ : Frame} {cond : Expr} {p : Nat} {ts : List Thunk} {rs₀ : List Place}
    {o₀ : Outcome} (hF : Finds w.ctx A op Φ cond p ts rs₀ o₀) (hn : ¬ o₀.HasPresent) :
    ∀ {M : Memo} {k : Nat} {t : Thunk} {rt : List Place} {o : Outcome}, ts[k]? = some t →
      (∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend op t' (k' + p), cond⟩ (.val (.bool false))) →
      MayOut w ⟨Φ.extend op t (k + p), cond⟩ (.val (.bool true)) →
      Forces M t rt o → (∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') → o = o₀ := by
  have hval : ∀ b : Bool, ¬ (Outcome.val (.bool b)).HasPresent := by
    rintro b ⟨s, hs, -⟩
    simp [Outcome.sources] at hs
  induction hF with
  | nil => intro M k t rt o ht; simp at ht
  | @isTrue p t₀ rest rt₀ o₀ hc hF₀ =>
    intro M k t rt o ht hf htr hF hr
    match k, ht with
    | 0, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact forcesM_pin hpin hF₀ hn hF hr
    | k + 1, _ =>
      have h0 := hf 0 t₀ (by omega) rfl
      rw [Nat.zero_add] at h0
      cases hpin _ _ _ hc (hval true) h0
  | @isFalse p t₀ rest rs o₀ hc _ ih =>
    intro M k t rt o ht hf htr hF hr
    match k, ht with
    | 0, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      rw [Nat.zero_add] at htr
      cases hpin _ _ _ hc (hval false) htr
    | k + 1, ht =>
      refine ih hn (k := k) ht (fun k' t' hk ht' => ?_) ?_ hF hr
      · have := hf (k' + 1) t' (by omega) ht'
        rwa [show k' + 1 + p = k' + (p + 1) by omega] at this
      · rwa [show k + 1 + p = k + (p + 1) by omega] at htr
  | @other p t₀ rest o₀ hc hnv =>
    intro M k t rt o ht hf htr hF hr
    match k, ht with
    | 0, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      rw [Nat.zero_add] at htr
      exact absurd (hpin _ _ _ hc hn htr).symm (hnv _)
    | k + 1, _ =>
      have h0 := hf 0 t₀ (by omega) rfl
      rw [Nat.zero_add] at h0
      exact absurd (hpin _ _ _ hc hn h0).symm (hnv _)

theorem val_not_present (v : Value) : ¬ (Outcome.val v).HasPresent := by
  rintro ⟨s, hs, -⟩
  simp [Outcome.sources] at hs

theorem member_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {rs₀ : List Place}
    {o₀ : Outcome} (hs : Step w.ctx A ⟨Φ, .project e l ds ty⟩ rs₀ o₀) (hn : ¬ o₀.HasPresent)
    {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hr : MayOut w ⟨j.frame l, m.expr⟩ o) : o = o₀ := by
  cases hs with
  | project he' hD' hm' h' =>
    cases hpin _ _ _ he' (val_not_present _) hj
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact hpin _ _ _ h' hn hr
  | projectNone he' hnv => exact absurd (hpin _ _ _ he' hn hj).symm (hnv _)

theorem head_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {Φ : Frame} {l : Expr} {rs₀ : List Place} {o₀ : Outcome}
    (hs : Step w.ctx A ⟨Φ, .first l⟩ rs₀ o₀) (hn : ¬ o₀.HasPresent) {M : Memo} {v : Value}
    {t : Thunk} {ts : List Thunk} {rt : List Place} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (t :: ts)) (hF : Forces M t rt o)
    (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : o = o₀ := by
  cases hs with
  | first hl' hv' hF' =>
    cases hpin _ _ _ hl' (val_not_present _) hl
    rw [hv] at hv'
    cases hv'
    exact forcesM_pin hpin hF' hn hF hr
  | firstEmpty hl' hv' =>
    cases hpin _ _ _ hl' (val_not_present _) hl
    rw [hv] at hv'
    cases hv'
  | firstNone hl' hnv => exact absurd (hpin _ _ _ hl' hn hl).symm (hnv _)

theorem tail_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {Φ : Frame} {l : Expr} {rs₀ : List Place} {o₀ : Outcome}
    (hs : Step w.ctx A ⟨Φ, .last l⟩ rs₀ o₀) (hn : ¬ o₀.HasPresent) {M : Memo} {v : Value}
    {t : Thunk} {ts : List Thunk} {rt : List Place} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some t)
    (hF : Forces M t rt o) (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : o = o₀ := by
  cases hs with
  | last hl' hv' ht' hF' =>
    cases hpin _ _ _ hl' (val_not_present _) hl
    rw [hv] at hv'
    cases hv'
    rw [ht] at ht'
    cases ht'
    exact forcesM_pin hpin hF' hn hF hr
  | lastEmpty hl' hv' =>
    cases hpin _ _ _ hl' (val_not_present _) hl
    rw [hv] at hv'
    cases hv'
    simp at ht
  | lastNone hl' hnv => exact absurd (hpin _ _ _ hl' hn hl).symm (hnv _)

theorem found_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {Φ : Frame} {l cond : Expr} {rs₀ : List Place} {o₀ : Outcome}
    (hs : Step w.ctx A ⟨Φ, .find l cond⟩ rs₀ o₀) (hn : ¬ o₀.HasPresent) {M : Memo} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} {rt : List Place} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts[k]? = some t)
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
    (hF : Forces M t rt o) (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : o = o₀ := by
  cases hs with
  | find hl' hv' hF' =>
    cases hpin _ _ _ hl' (val_not_present _) hl
    rw [hv] at hv'
    cases hv'
    exact finds_pin hpin hF' hn ht hf hc hF hr
  | findNone hl' hnv => exact absurd (hpin _ _ _ hl' hn hl).symm (hnv _)

theorem keys_pin (hpin : ∀ ρ a x, A ρ = some a → ¬ a.HasPresent → MayOut w ρ x → x = a)
    {Φ : Frame} {x l : Expr} {b : Bool} {rs₀ : List Place} {o₀ : Outcome}
    (hs : Step w.ctx A ⟨Φ, x⟩ rs₀ o₀) (hn : ¬ o₀.HasPresent)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {v : Value}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hK : KeysW w ts rs os)
    (ho : strict os (keyedOut w.ctx Φ b) = some o) : o = o₀ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hs with
    | unique hl' hv' hK' ho' =>
      cases hpin _ _ _ hl' (val_not_present _) hl
      rw [hv] at hv'
      cases hv'
      rw [keysW_pin hpin hK hK' (fun x hx hp => hn (strict_hasPresent ho' hx hp))] at ho
      rw [ho] at ho'
      exact Option.some.inj ho'
    | uniqueNone hl' hnv => exact absurd (hpin _ _ _ hl' hn hl).symm (hnv _)
  · cases hs with
    | index hl' hv' hK' ho' =>
      cases hpin _ _ _ hl' (val_not_present _) hl
      rw [hv] at hv'
      cases hv'
      rw [keysW_pin hpin hK hK' (fun x hx hp => hn (strict_hasPresent ho' hx hp))] at ho
      rw [ho] at ho'
      exact Option.some.inj ho'
    | indexNone hl' hnv => exact absurd (hpin _ _ _ hl' hn hl).symm (hnv _)

end NonRel

/-- **Pinned** (L2): in an answer of an accepted request in which every entry is of `PlacedIn` or read
later, an entry whose outcome holds no `present` source has that outcome as its only outcome in the
world of the requests that widen the request. -/
theorem pinned {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → ¬ e.outcome.HasPresent →
      ∀ o, MayOut (c.widening A L) e.place o → o = e.outcome := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he hnp o ho
    have hmem := List.mem_of_getElem? he
    have hpos := entry_positions hS hA hall hmem
    refine MayOut.eq_of hnp hpos ?_ ?_ ?_ ?_ ho rfl
    · intro M rs o' hs hr
      have hpin : ∀ ρ a x, Memo.ofEntries (es.take i) ρ = some a → ¬ a.HasPresent →
          MayOut (c.widening A L) ρ x → x = a := by
        intro ρ a x hM hn hx
        obtain ⟨k, a', hk, hka, hap, hao⟩ := Memo.ofEntries_take hM
        subst hao
        rw [← hap] at hx
        exact ih k hk a' hka hn x hx
      generalize hπ : e.place = π at hs
      cases hs with
      | step hs _ _ _ =>
        subst hπ
        let M3 : Memo := fun r => if r ∈ rs then M r else none
        have hs3 : Step c M3 e.place rs o' := by
          refine Step.congr hs ?_
          intro r hr
          simp [M3, hr]
        rw [Ctx.eq_withReq (c := c) (c' := c) rfl rfl rfl] at hs3
        have hR : (Memo.ofEntries (es.take i)).Rel M3 := by
          intro π' o1 o2 hM hM3
          have hin : π' ∈ rs := by
            by_contra hn
            simp [M3, hn] at hM3
          have hM' : M π' = some o2 := by simpa [M3, hin] using hM3
          have hmay := hr π' hin o2 hM'
          obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hM
          subst hao
          by_cases hf : a.outcome.HasPresent
          · refine Ob.triv ?_ ((Outcome.hasPresent_iff_not_allFinal _).mp hf)
            intro v hv
            rw [hv] at hf
            obtain ⟨s, hs, -⟩ := hf
            simp [Outcome.sources] at hs
          · rw [← hap] at hmay
            rw [ih k hk a hka hf o2 hmay]
            exact Ob.refl _
        have hob := Step.ob hR (fun _ _ h => h) (fun _ h h' => absurd h h')
          (fun _ _ _ _ h => h) (hA.2 i e he) hs3
        exact hob.2 (Outcome.allFinal_of_not_hasPresent hnp)
      | supplied hb hD hm hs _ =>
        refine absurd (given_hasPresent hS hA hall he hπ hb ?_) hnp
        rcases hs with hs | ⟨rv, f, hr, hsh, hf, hp⟩
        · exact Or.inl hs
        · exact Or.inr ⟨rv, f, _, _, hr, hD, hm, hsh, hf, hp⟩
      | openReads hb _ _ hs => exact absurd (given_hasPresent hS hA hall he hπ hb (Or.inl hs)) hnp
      | member hj hD hm h =>
        have hsA := hA.2 i e he
        rw [hπ] at hsA
        exact member_pin hpin hsA hnp hj hD hm (hr _ (by simp) _ h)
      | head hl hv hF =>
        have hsA := hA.2 i e he
        rw [hπ] at hsA
        exact head_pin hpin hsA hnp hl hv hF (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
      | tail hl hv ht hF =>
        have hsA := hA.2 i e he
        rw [hπ] at hsA
        exact tail_pin hpin hsA hnp hl hv ht hF (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
      | found hl hv ht hf hc hF _ =>
        have hsA := hA.2 i e he
        rw [hπ] at hsA
        exact found_pin hpin hsA hnp hl hv ht hf hc hF
          (fun r hr' => hr r (List.mem_append_right _ hr'))
      | keys hx hl hv hK ho =>
        have hsA := hA.2 i e he
        rw [hπ] at hsA
        exact keys_pin hpin hsA hnp hx hl hv hK ho
    · intro x l o₁ hx hpk ho₁
      have hstep := hA.2 i e he
      rcases hpl : e.place with ⟨Φ, x'⟩
      rw [hpl] at hstep hx ho₁
      simp only at hx ho₁
      subst hx
      obtain ⟨ol, -, hM, himp⟩ : ∃ ol, (⟨Φ, l⟩ : Place) ∈ e.reads ∧
          Memo.ofEntries (es.take i) ⟨Φ, l⟩ = some ol ∧ (ol.HasPresent → e.outcome.HasPresent) := by
        rcases hpk with hpk | ⟨b, rfl⟩
        · exact hstep.pick_reads hpk
        · exact hstep.product_reads
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hM
      have hnl : ¬ ol.HasPresent := fun h => hnp (himp h)
      rw [← hao] at hnl
      rw [← hap] at ho₁
      rw [ih k hk a hka hnl o₁ ho₁]
      exact hnl
    · intro l fb D m hx hb hD hm hs
      have hpl : e.place = ⟨e.place.frame, .given l fb⟩ := by
        rcases hq : e.place with ⟨Φ, x⟩
        rw [hq] at hx
        simp only at hx
        rw [hx]
      refine hnp (given_hasPresent hS hA hall he hpl hb ?_)
      rcases hs with hs | ⟨rv, f, hr, hsh, hf, hp⟩
      · exact Or.inl hs
      · exact Or.inr ⟨rv, f, _, _, hr, hD, hm, hsh, hf, hp⟩
    · intro l b hb hc
      have hmb : MayBePresent (c.widening A L) ⟨e.place.frame, l⟩ :=
        QueryDepthW.Fix.fix_changes (QueryDepthW.Fix.fix_exists hS) hc
      have hstep := hA.2 i e he
      rcases hpl : e.place with ⟨Φ, x⟩
      rw [hpl] at hstep hb hmb
      obtain ⟨ol, -, hM, himp⟩ := hstep.bodyOp_reads hb
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hM
      have hnl : ¬ ol.HasPresent := fun h => hnp (himp h)
      rw [← hao] at hnl
      obtain ⟨o₁, ho₁, hp₁⟩ := hmb
      rw [← hap] at ho₁
      rw [ih k hk a hka hnl o₁ ho₁] at hp₁
      exact hnl hp₁

/-- **Pinned**, for the answer of `total`. -/
theorem pinned_total {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es)
    (hp : ¬ e.outcome.HasPresent) : ∀ o, MayOut (c.widening A L) e.place o → o = e.outcome := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact pinned hS hT.1 hT.placedIn i e hi hp

/-- A place of the answer of `total` whose outcome has no `present` source may have none in the
world of the requests that widen the request. -/
theorem not_mayBePresent_total {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es)
    (hp : ¬ e.outcome.HasPresent) : ¬ MayBePresent (c.widening A L) e.place := by
  rintro ⟨o, ho, hop⟩
  rw [pinned_total hS hT he hp o ho] at hop
  exact hp hop

end Lemma.Ir
