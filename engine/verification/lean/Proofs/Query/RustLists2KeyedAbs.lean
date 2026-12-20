module

public import Proofs.Query.RustLists2Keys
public import Proofs.Query.RustLists1EndSpec
public import Proofs.Query.RustLists1BodySpec

/-! **`unique` and `index` over what `astep/lists.rs` has collected**, in a query world.

- `elemOk_iff`, `elemReads_iff`: over the places looked up, the Rust's test of an element is `KeyOK`
  and the places collected are those that `AStep.keys` reads for it (`KeyReadAt`).
- `below_key`: a key place of an instance that an element may be is below the place.
- `KeyedFix`: the entries fixed are the one outcome of each place collected. Then the steps over
  witnesses that have these entries are, class by class and read by read, the runs of the abstract
  step (`keyed_wit_real`, `keyed_real_wit`), and they read only places given (`keyed_wit_reads`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank Lemma.Ir.Decide
open Lemma.Ir.RankPrefix

variable {w : Late.World} {A : Annotations} {gv : List Place} {R : Place → ARec}

/-! ## What is collected for an element -/

/-- The instances of an element are those it may be forced to, when its place is given. -/
theorem mem_elemVals (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ)) {t : Thunk}
    (hrd : ∀ ρ ∈ t.reads, ρ ∈ gv) {j : Instance} :
    Value.inst j ∈ elemVals (repOf R) t ↔ Late.ForceOut w t (.val (.inst j)) := by
  cases t with
  | ready u =>
    rw [forceOut_ready_iff]
    simp only [elemVals, List.mem_singleton, Outcome.val.injEq]
  | pending e Ψ =>
    rw [forceOut_pending_iff]
    have hA := hEx ⟨Ψ, e⟩ (hrd ⟨Ψ, e⟩ (by simp [Thunk.reads]))
    simp only [elemVals, List.mem_map, Value.inst.injEq, exists_eq_right]
    exact (hA.insts j).symm

/-- Over the key places looked up, the test that all have an outcome is that. -/
theorem keysOut_iff (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ)) {ps : List Place}
    (h : KeysLooked gv R ps) :
    ps.all (fun p => !(repOf R p).isEmptyB) = true ↔ ∀ p ∈ ps, ∃ x, Late.MayOut w p x := by
  have key : ∀ p ∈ gv, (!(repOf R p).isEmptyB) = true ↔ ∃ x, Late.MayOut w p x := by
    intro p hp
    have := rep_isEmpty (hEx p hp)
    cases hb : (repOf R p).isEmptyB with
    | true => simpa using this.mp hb
    | false =>
      simp only [Bool.not_false, true_iff]
      by_contra hn
      have := this.mpr hn
      rw [hb] at this
      cases this
  rcases h with h | ⟨d, σ, hd, he, ht⟩
  · rw [List.all_eq_true]
    exact forall₂_congr fun p hp => key p (h p hp)
  · have hσ : σ ∈ ps := List.mem_of_getElem? hd
    have hσg : σ ∈ gv := ht σ (List.mem_of_getElem? (i := d) (by
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self d)]; exact hd))
    constructor
    · intro hall
      have := List.all_eq_true.mp hall σ hσ
      rw [show (repOf R σ).isEmptyB = true from he] at this
      cases this
    · intro hall
      exact absurd (hall σ hσ) ((rep_isEmpty (hEx σ hσg)).mp he)

section Elem

variable (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ)) {t : Thunk} (hlk : ElemLooked gv R w.ctx.prog t)
include hEx hlk

theorem valOk_iff {j : Instance} (hj : Late.ForceOut w t (.val (.inst j))) :
    valOk w.ctx.prog (repOf R) (.inst j) = true ↔ ∃ ps, keyPlaces w.ctx.prog j = some ps ∧
      ∀ p ∈ ps, ∃ x, Late.MayOut w p x := by
  cases hk : keyPlaces w.ctx.prog j with
  | none => simp [valOk, hk]
  | some ps =>
    have h := keysOut_iff hEx (hlk.2 _ ((mem_elemVals hEx hlk.1).mpr hj) j ps rfl hk)
    simp only [valOk, hk, Option.some.injEq, exists_eq_left']
    exact h

/-- **The test of an element** of the Rust is whether it may be keyed. -/
theorem elemOk_iff : elemOk w.ctx.prog (repOf R) t = true ↔ KeyOK w t := by
  unfold elemOk KeyOK
  rw [Bool.or_eq_true, List.any_eq_true]
  refine or_congr ?_ ⟨?_, ?_⟩
  · cases t with
    | ready u =>
      simp only [elemViolation, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro o ho hn
      exact hn u (forceOut_ready_iff.mp ho)
    | pending e Ψ =>
      simp only [elemViolation, forceOut_pending_iff]
      exact rep_mayViolation (hEx _ (hlk.1 ⟨Ψ, e⟩ (by simp [Thunk.reads])))
  · rintro ⟨u, hu, hok⟩
    cases u with
    | inst j =>
      have hj := (mem_elemVals hEx hlk.1).mp hu
      obtain ⟨ps, hk, hall⟩ := (valOk_iff hEx hlk hj).mp hok
      exact ⟨j, ps, hj, hk, hall⟩
    | _ => simp [valOk] at hok
  · rintro ⟨j, ps, hj, hk, hall⟩
    exact ⟨.inst j, (mem_elemVals hEx hlk.1).mpr hj, (valOk_iff hEx hlk hj).mpr ⟨ps, hk, hall⟩⟩

/-- **The places collected for an element** are those that a run may read for it. -/
theorem elemReads_iff {r : Place} : r ∈ elemReads w.ctx.prog (repOf R) t ↔ KeyReadAt w t r := by
  unfold elemReads KeyReadAt
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, hu, hr⟩
    cases u with
    | inst j =>
      have hj := (mem_elemVals hEx hlk.1).mp hu
      cases hk : keyPlaces w.ctx.prog j with
      | none => simp [valKeys, hk] at hr
      | some ps =>
        simp only [valKeys, hk] at hr
        split at hr
        · next hall =>
          exact ⟨j, ps, hj, hk,
            (keysOut_iff hEx (hlk.2 _ hu j ps rfl hk)).mp hall, hr⟩
        · cases hr
    | _ => simp [valKeys] at hr
  · rintro ⟨j, ps, hj, hk, hall, hr⟩
    have hu := (mem_elemVals hEx hlk.1).mpr hj
    refine ⟨.inst j, hu, ?_⟩
    simp only [valKeys, hk, (keysOut_iff hEx (hlk.2 _ hu j ps rfl hk)).mpr hall, ↓reduceIte]
    exact hr

/-- The places collected for an element are given. -/
theorem elemReads_gv {r : Place} (hr : KeyReadAt w t r) : r ∈ gv := by
  rcases hr with hr | ⟨j, ps, hj, hk, hall, hr⟩
  · exact hlk.1 r hr
  · rcases hlk.2 _ ((mem_elemVals hEx hlk.1).mpr hj) j ps rfl hk with h | ⟨d, σ, hd, he, ht⟩
    · exact h r hr
    · have hσg : σ ∈ gv := ht σ (List.mem_of_getElem? (i := d) (by
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self d)]; exact hd))
      exact absurd (hall σ (List.mem_of_getElem? hd)) ((rep_isEmpty (hEx σ hσg)).mp he)

end Elem

theorem mem_listReads {P : Program} {Rp : Place → ARep} {ts : List Thunk} {r : Place} :
    r ∈ listReads P Rp ts ↔ ∃ t ∈ ts, r ∈ elemReads P Rp t := by
  simp only [listReads, List.mem_flatMap]

/-! ## The runs of `unique` and `index` -/

section Runs

variable {Φ : Ir.Frame} {x l : Expr} {b : Bool}

theorem keyed_listOf (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) :
    listOf? x = some l := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem keyed_bodyOp (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) :
    x.bodyOp? = none := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- The steps of `unique` and `index`. -/
theorem keyed_step_iff (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {c : Ctx}
    {M : Memo} {rs : List Place} {o : Outcome} :
    Lemma.Ir.Step c M ⟨Φ, x⟩ rs o ↔
      (∃ v ts rk os, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rk os ∧
        strict os (keyedOut c Φ b) = some o ∧ rs = ⟨Φ, l⟩ :: rk) ∨
      (M ⟨Φ, l⟩ = some o ∧ o.NoValue ∧ rs = [⟨Φ, l⟩]) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · intro h
      cases h with
      | unique h1 h2 h3 h4 => exact Or.inl ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩
      | uniqueNone h1 h2 => exact Or.inr ⟨h1, h2, rfl⟩
    · rintro (⟨v, ts, rk, os, h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩)
      · exact .unique h1 h2 h3 h4
      · exact .uniqueNone h1 h2
  · constructor
    · intro h
      cases h with
      | index h1 h2 h3 h4 => exact Or.inl ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩
      | indexNone h1 h2 => exact Or.inr ⟨h1, h2, rfl⟩
    · rintro (⟨v, ts, rk, os, h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩)
      · exact .index h1 h2 h3 h4
      · exact .indexNone h1 h2

/-- The runs of `unique` and `index`: over a list that the list place may have, or a violation of
the list place passed on. -/
theorem keyed_runs (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    {rs : List Place} {o : Outcome} (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    (∃ v ts rk os, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ Late.KeysW w ts rk os ∧
      strict os (keyedOut w.ctx Φ b) = some o ∧ rs = ⟨Φ, l⟩ :: rk) ∨
    (Late.MayOut w ⟨Φ, l⟩ o ∧ o.NoValue ∧ rs = [⟨Φ, l⟩]) := by
  have key : ∀ l' b', ((x = .unique l' ∧ b' = false) ∨ (x = .index l' ∧ b' = true)) →
      l' = l ∧ b' = b := by
    intro l' b' h
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> cases h <;>
      exact ⟨rfl, rfl⟩
  cases hA with
  | step hs =>
    rcases (keyed_step_iff hx).mp hs with ⟨v, ts, rk, os, h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact Or.inl ⟨v, ts, rk, os, hV _ List.mem_cons_self _ h1, h2,
        keysW_of_keys h3 (Lemma.Ir.QueryDepthW.Family.valid_sub hV fun r h => List.mem_cons_of_mem _ h), h4, rfl⟩
    · exact Or.inr ⟨hV _ List.mem_cons_self _ h1, h2, rfl⟩
  | keys hx' hl hv hK ho =>
    obtain ⟨rfl, rfl⟩ := key _ _ hx'
    exact Or.inl ⟨_, _, _, _, hl, hv, hK, ho, rfl⟩
  | _ => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all

/-- A step over a memo of the world is a run. -/
theorem keyed_aStep (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    {rs : List Place} {o : Outcome} (h : Lemma.Ir.Step w.ctx M ⟨Φ, x⟩ rs o)
    (hl : w.CutAt Φ l → Late.Short ⟨Φ, x⟩ l rs o) : Late.AStep w M ⟨Φ, x⟩ rs o :=
  .step h (listOp_notElement (keyed_listOf hx)) (fun l' b' hb => by
    rw [keyed_bodyOp hx] at hb; cases hb) fun y hy hc => by
    obtain rfl : l = y := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Option.some.inj hy
    exact hl hc

/-- The step of `unique` or `index` over a list place whose elements are read late reads the list
alone. -/
theorem keyed_cut_reads (hx : x = .unique l ∨ x = .index l) (hc : w.CutAt Φ l) {M : Memo}
    {rs : List Place} {o : Outcome} (h : Late.AStep w M ⟨Φ, x⟩ rs o) : rs = [⟨Φ, l⟩] := by
  cases h with
  | step _ _ _ hl =>
    rcases (hl l (by rcases hx with rfl | rfl <;> rfl) hc).1 with h | ⟨_, _, h⟩
    · exact h
    · rcases hx with rfl | rfl <;> cases h
  | keys hx' _ _ _ _ hn =>
    refine absurd ?_ hn
    rcases hx with rfl | rfl <;> rcases hx' with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h <;> exact hc
  | _ => rcases hx with h | h <;> cases h

/-- **A key place of an instance that an element of the list may be is below the place.** -/
theorem below_key (F : FamWorld w A) (hx : x = .unique l ∨ x = .index l) (hg : Late.GoodP w A ⟨Φ, x⟩)
    (hgl : Late.GoodP w A ⟨Φ, l⟩) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩) {v : Value} {ts : List Thunk}
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts)
    {j : Instance} (hj : Late.ForceOut w t (.val (.inst j))) {ps : List Place}
    (hk : keyPlaces w.ctx.prog j = some ps) {σ : Place} (hσ : σ ∈ ps) : Below w A ⟨Φ, x⟩ σ := by
  classical
  have hne : ∀ e Ψ, t = .pending e Ψ → (⟨Ψ, e⟩ : Place) ≠ ⟨Φ, l⟩ := by
    rintro e Ψ rfl he
    rw [forceOut_pending_iff, he] at hj
    have := pinned F hgl hnt hl hj
    cases this
    simp [Value.asList?] at hv
  refine below_of_mu (not_leaf_of ?_ ?_) (Late.via_rank
    (M := fun q => if q = ⟨Φ, l⟩ then some (.val v) else some (.val (.inst j)))
    (pre := ⟨Φ, l⟩ :: t.reads) F hg ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (.keyPlace (rt := t.reads) hx List.mem_cons_self (by simp) hv ht ?_
      (fun r hr => List.mem_cons_of_mem _ hr) hk hσ))
    (Late.within_key F.ranked hgl (fun h => hnt (F.changes _ h)) hl hv ht hj hk hσ)
  · rintro f n args (rfl : x = _); simp at hx
  · rintro l fb (rfl : x = _); simp at hx
  · intro r hr o ho
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [↓reduceIte, Option.some.injEq] at ho
      exact ho ▸ hl
    · cases t with
      | ready u => simp [Thunk.reads] at hr
      | pending e Ψ =>
        cases List.mem_singleton.mp hr
        simp only [hne e Ψ rfl, ↓reduceIte, Option.some.injEq] at ho
        exact ho ▸ forceOut_pending_iff.mp hj
  · intro y hy _ hc
    obtain rfl : l = y := by rcases hx with rfl | rfl <;> exact Option.some.inj hy
    exact hnt (F.changes _ hc.2)
  · intro l' b' hb
    rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb
  · intro h
    rcases hx with rfl | rfl <;> exact h
  · rintro f n args (rfl : x = _); simp at hx
  · rintro m u (rfl : x = _); simp at hx
  · rintro fs (rfl : x = _); simp at hx
  · cases t with
    | ready u => cases forceOut_ready_iff.mp hj; exact .ready
    | pending e Ψ => exact .pending (by simp [hne e Ψ rfl])

theorem wanted_key (F : FamWorld w A) (hx : x = .unique l ∨ x = .index l) (hg : Late.GoodP w A ⟨Φ, x⟩)
    (hgl : Late.GoodP w A ⟨Φ, l⟩) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩) {v : Value} {ts : List Thunk}
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts)
    {j : Instance} (hj : Late.ForceOut w t (.val (.inst j))) {ps : List Place}
    (hk : keyPlaces w.ctx.prog j = some ps) {σ : Place} (hσ : σ ∈ ps) : Wanted w A ⟨Φ, x⟩ σ := by
  refine ⟨below_key F hx hg hgl hnt hl hv ht hj hk hσ, .key hx ⟨hgl, hl⟩ hv ht ?_ hk hσ⟩
  cases t with
  | ready u => cases forceOut_ready_iff.mp hj; exact .inl rfl
  | pending e Ψ =>
    have hr : (⟨Ψ, e⟩ : Place) ∈ (Thunk.pending e Ψ).reads := by simp [Thunk.reads]
    exact .inr ⟨_, hr, (below_picked F hg (by
      rcases hx with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) (fun h => hnt (F.changes _ h)) hl hv ht hr).1,
      forceOut_pending_iff.mp hj⟩

end Runs

/-! ## The fixed entries -/

/-- **A strict operation keeps the class** of its operands when the operands on the right have no
`present` source. -/
theorem strict_cov_np {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    (hnp : ∀ x ∈ os', ¬ x.HasPresent) {f : List Value → Option Outcome} {o : Outcome}
    (ho : strict os f = some o) : ∃ o', strict os' f = some o' ∧ WCov o o' := by
  by_cases h' : os'.all Outcome.IsVal = true
  · rw [f2_isVal hc h'] at ho
    exact ⟨o, ho, WCov.same⟩
  · obtain ⟨o', ho', -, -⟩ := combined_some h'
    have hs' : strict os' f = some o' := by
      unfold strict
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      exact ho'
    refine ⟨o', hs', ?_⟩
    have h : ¬ os.all Outcome.IsVal = true := by
      intro h
      obtain ⟨x', hx', hxn'⟩ := not_all_val h'
      exact hnp x' hx' (all_val_present hc h hx' hxn')
    unfold strict at ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at ho
    exact combined_cov hc ho ho'

/-- **The entries fixed for `unique` and `index`**: a witness of each place collected, none of which
may have a `present` source, for every list that the list place may have. -/
structure KeyedFix (w : Late.World) (A : Annotations) (gv : List Place) (R : Place → ARec)
    (ρl : Place) (F : List Entry) : Prop where
  fix : FixOk w A R .pass F
  given : ∀ e ∈ F, e.place ∈ gv
  absent : ∀ e ∈ F, ¬ Late.MayBePresent w e.place
  listIn : ρl ∈ gv
  list : ¬ Late.MayBePresent w ρl
  looked : ∀ v ts, Late.MayOut w ρl (.val v) → v.asList? = some ts →
    ∀ t ∈ ts, ElemLooked gv R w.ctx.prog t ∧ KeyOK w t
  places : ∀ v ts, Late.MayOut w ρl (.val v) → v.asList? = some ts →
    ∀ r ∈ listReads w.ctx.prog (repOf R) ts, ∃ e ∈ F, e.place = r
  room : ∀ v ts, Late.MayOut w ρl (.val v) → v.asList? = some ts →
    ts.length + (listReads w.ctx.prog (repOf R) ts).length ≤ heapRoom

theorem le_flatMap_length {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- A thunk that may be forced is forced in a memo of the same classes. -/
theorem forces_of_memo {M : Memo} {t : Thunk} {o : Outcome} (h : Late.ForceOut w t o)
    (hM : ∀ r ∈ t.reads, ∃ y, M r = some y ∧ ∀ o, Late.MayOut w r o → WCov o y) :
    ∃ o', Forces M t t.reads o' ∧ WCov o o' := by
  cases h with
  | ready => exact ⟨_, .ready, .same⟩
  | @pending e Ψ _ h =>
    obtain ⟨y, hy, hc⟩ := hM ⟨Ψ, e⟩ (by simp [Thunk.reads])
    exact ⟨y, .pending hy, hc o h⟩

/-- An outcome with no value that a run of `Keys` reads is that of a place it reads. -/
theorem keys_mem_noValue {c : Ctx} {M : Memo} : ∀ {ts : List Thunk} {rk : List Place}
    {os : List Outcome}, Keys c M ts rk os → ∀ y ∈ os, y.NoValue → ∃ r ∈ rk, M r = some y
  | _, _, _, .nil, y, hy, _ => by cases hy
  | _, _, _, .cons hf hp hk hr, y, hy, hn => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd rfl (hn _)
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨r, hr', h⟩ := hk.mem_out y hy
      exact ⟨r, by simp [hr'], h⟩
    · obtain ⟨r, hr', h⟩ := keys_mem_noValue hr y hy hn
      exact ⟨r, by simp [hr'], h⟩
  | _, _, _, .none hf hn' hr, y, hy, hn => by
    rcases List.mem_cons.mp hy with rfl | hy
    · cases hf with
      | ready => exact absurd rfl (hn _)
      | pending h => exact ⟨_, by simp, h⟩
    · obtain ⟨r, hr', h⟩ := keys_mem_noValue hr y hy hn
      exact ⟨r, by simp [hr'], h⟩

/-- A memo that has the entries fixed, and witnesses elsewhere, holds witnesses. -/
theorem witF_all {m : Mode} {F : List Entry} (hF : FixOk w A R m F) {M : Memo} (hM : ExtOf F M)
    {rs : List Place} (hW : ∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ∀ x, M ρ = some x →
      x ∈ witnesses w.ctx ρ (R ρ).rep m) : WitMemo w.ctx R m rs M := by
  intro ρ hρ y hy
  cases hFr : Memo.ofEntries F ρ with
  | none => exact hW ρ hρ hFr y hy
  | some z =>
    obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists hFr
    rw [hM _ _ hFr] at hy
    cases hy
    exact hF.wit e he

/-- A run of `Keys` over a memo of the same classes. -/
theorem keys_mcov {c : Ctx} {M M' : Memo} {rs : List Place} (hC : MCov .pass M M' rs) :
    ∀ {ts : List Thunk} {rk : List Place} {os : List Outcome}, Keys c M ts rk os →
      (∀ r ∈ rk, r ∈ rs) → ∃ os', Keys c M' ts rk os' ∧ List.Forall₂ WCov os os'
  | _, _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | _, _, _, .cons hf hp hk hr, hs => by
    obtain ⟨o', hf', hc⟩ := forces_cov hC hf fun r h => hs r (by simp [h])
    cases wcov_inst hc
    obtain ⟨oks', hk', hck⟩ := gets_cov hC hk fun r h => hs r (by simp [h])
    obtain ⟨os', hr', hcr⟩ := keys_mcov hC hr fun r h => hs r (by simp [h])
    exact ⟨_, .cons hf' hp hk' hr', .cons hc (List.rel_append hck hcr)⟩
  | _, _, _, .none hf hn hr, hs => by
    obtain ⟨o', hf', hc⟩ := forces_cov hC hf fun r h => hs r (by simp [h])
    obtain ⟨os', hr', hcr⟩ := keys_mcov hC hr fun r h => hs r (by simp [h])
    exact ⟨_, .none hf' (wcov_noValue hc hn) hr', .cons hc hcr⟩

/-- A run of `KeysW` over a memo of the same classes. -/
theorem keysW_mcov {M : Memo} : ∀ {ts : List Thunk} {rk : List Place} {os : List Outcome},
    Late.KeysW w ts rk os → (∀ r ∈ rk, ∃ y, M r = some y ∧ ∀ o, Late.MayOut w r o → WCov o y) →
      ∃ os', Keys w.ctx M ts rk os' ∧ List.Forall₂ WCov os os'
  | _, _, _, .nil, _ => ⟨[], .nil, .nil⟩
  | t :: ts, _, _, .cons (ps := ps) (oks := oks) hf hp hl hk hr, hM => by
    obtain ⟨o', hf', hc⟩ := forces_of_memo hf fun r h => hM r (by simp [h])
    cases wcov_inst hc
    obtain ⟨os', hr', hcr⟩ := keysW_mcov hr fun r h => hM r (by simp [h])
    obtain ⟨oks', hG⟩ := gets_exists (M := M) (ps := ps) fun p h =>
      (hM p (by simp [h])).imp fun y hy => hy.1
    have hck : List.Forall₂ WCov oks oks' := by
      refine Lemma.Ir.QuerySimStepList.forall₂_of_idx (by rw [hl, Lemma.Ir.Gets.length_eq hG]) fun n o o' h1 h2 => ?_
      have hn : n < ps.length := hl ▸ (List.getElem?_eq_some_iff.mp h1).1
      have hp' := List.getElem?_eq_getElem hn
      obtain ⟨y, hy, hcy⟩ := hM ps[n] (by simp [List.getElem_mem hn])
      have := idx_of_f2 (gets_iff.mp hG) n _ _ hp' h2
      rw [hy] at this
      cases this
      exact hcy o (hk n _ o hp' h1)
    exact ⟨_, .cons hf' hp hG hr', .cons hc (List.rel_append hck hcr)⟩
  | t :: ts, _, _, .none hf hn hr, hM => by
    obtain ⟨o', hf', hc⟩ := forces_of_memo hf fun r h => hM r (by simp [h])
    obtain ⟨os', hr', hcr⟩ := keysW_mcov hr fun r h => hM r (by simp [h])
    exact ⟨_, .none hf' (wcov_noValue hc hn) hr', .cons hc hcr⟩

section Fix

variable (F0 : FamWorld w A) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ)) (hgd : ∀ ρ ∈ gv, Late.GoodP w A ρ)
  {Φ : Ir.Frame} {x l : Expr} {b : Bool} {F : List Entry} (K : KeyedFix w A gv R ⟨Φ, l⟩ F)
include F0 hEx hgd K

/-- What a memo that has the entries fixed holds at a place collected is of the class of the one
outcome of the place. -/
theorem fixed_at {M : Memo} (hM : ExtOf F M) {r : Place} (hr : ∃ e ∈ F, e.place = r) :
    ∃ y, M r = some y ∧ y ∈ witnesses w.ctx r (R r).rep .pass ∧
      ∀ o, Late.MayOut w r o → WCov o y := by
  obtain ⟨e, he, rfl⟩ := hr
  have hy := K.fix.wit e he
  refine ⟨e.outcome, hM _ _ (Memo.ofEntries_of_mem K.fix.nodup he), hy, fun o ho => ?_⟩
  have hg := K.given e he
  obtain ⟨x', hx', hc, -⟩ := witness_real (hEx _ hg) w.ctx .pass hy
  rw [pinned F0 (hgd _ hg) (K.absent e he) ho hx']
  exact hc

/-- An instance that an element is in a memo that has the entries fixed is one it may be. -/
theorem fixed_forces {M : Memo} (hM : ExtOf F M) {t : Thunk}
    (ht : ∀ r ∈ t.reads, ∃ e ∈ F, e.place = r) {rt : List Place} {u : Value}
    (hf : Forces M t rt (.val u)) : Late.ForceOut w t (.val u) := by
  cases hf with
  | ready => exact .ready
  | @pending e Ψ _ h =>
    obtain ⟨y, hy, hw, -⟩ := fixed_at F0 hEx hgd K hM (ht ⟨Ψ, e⟩ (by simp [Thunk.reads]))
    rw [h] at hy
    cases hy
    obtain ⟨e', he', hpe⟩ := ht ⟨Ψ, e⟩ (by simp [Thunk.reads])
    obtain ⟨x', hx', -, hv⟩ := witness_real (hEx _ (hpe ▸ K.given e' he')) w.ctx .pass hw
    rw [hv u rfl] at hx'
    exact .pending hx'

omit hEx in
/-- An element whose place may have no `present` source has one outcome. -/
theorem fixed_one {t : Thunk} (ht : ∀ r ∈ t.reads, ∃ e ∈ F, e.place = r) {o o' : Outcome}
    (h : Late.ForceOut w t o) (h' : Late.ForceOut w t o') : o = o' := by
  cases h with
  | ready => cases h'; rfl
  | @pending e Ψ _ h =>
    rw [forceOut_pending_iff] at h'
    obtain ⟨e', he', hpe⟩ := ht ⟨Ψ, e⟩ (by simp [Thunk.reads])
    exact pinned F0 (hgd _ (hpe ▸ K.given e' he')) (hpe ▸ K.absent e' he') h h'

/-- **A run of `Keys` over a memo that has the entries fixed** reads only places collected, and as
many outcomes as they and the elements are, at most. -/
theorem fixed_keys {M : Memo} (hM : ExtOf F M) : ∀ {ts : List Thunk} {rk : List Place}
    {os : List Outcome}, Keys w.ctx M ts rk os →
    (∀ t ∈ ts, ElemLooked gv R w.ctx.prog t ∧ KeyOK w t) →
    (∀ r ∈ listReads w.ctx.prog (repOf R) ts, ∃ e ∈ F, e.place = r) →
    (∀ r ∈ rk, r ∈ listReads w.ctx.prog (repOf R) ts) ∧
      os.length ≤ ts.length + (listReads w.ctx.prog (repOf R) ts).length
  | _, _, _, .nil, _, _ => by simp
  | t :: ts, _, _, .cons (j := j) (ps := ps) (oks := oks) hf hp hk hr, hlk, hin => by
    have hcons : ∀ r, r ∈ listReads w.ctx.prog (repOf R) (t :: ts) ↔
        r ∈ elemReads w.ctx.prog (repOf R) t ∨ r ∈ listReads w.ctx.prog (repOf R) ts := by
      intro r; simp [listReads]
    obtain ⟨h1, h2⟩ := fixed_keys hM hr (fun t' ht' => hlk t' (List.mem_cons_of_mem _ ht'))
      fun r hr' => hin r ((hcons r).mpr (Or.inr hr'))
    obtain ⟨hl, hok⟩ := hlk t List.mem_cons_self
    have htr : ∀ r ∈ t.reads, ∃ e ∈ F, e.place = r := fun r hr' =>
      hin r ((hcons r).mpr (Or.inl (List.mem_append_left _ hr')))
    have hj := fixed_forces F0 hEx hgd K hM htr hf
    have hall : ∀ p ∈ ps, ∃ y, Late.MayOut w p y := by
      rcases hok with ⟨o, ho, hn⟩ | ⟨j', ps', hj', hp', hall⟩
      · exact absurd (fixed_one F0 hgd K htr ho hj) (hn _)
      · cases fixed_one F0 hgd K htr hj' hj
        rw [hp] at hp'
        cases hp'
        exact hall
    have hrt := Lemma.Ir.QuerySimStepList.forces_reads hf
    subst hrt
    have hvk : valKeys w.ctx.prog (repOf R) (.inst j) = ps := by
      have hu := (mem_elemVals hEx hl.1).mpr hj
      simp only [valKeys, hp, (keysOut_iff hEx (hl.2 _ hu j ps rfl hp)).mpr hall, ↓reduceIte]
    have hlen : ps.length ≤ (elemReads w.ctx.prog (repOf R) t).length := by
      have := le_flatMap_length (valKeys w.ctx.prog (repOf R))
        ((mem_elemVals hEx hl.1).mpr hj)
      rw [hvk] at this
      simp only [elemReads, List.length_append]
      omega
    refine ⟨fun r hr' => (hcons r).mpr ?_, ?_⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact Or.inl (List.mem_append_left _ hr')
        · exact Or.inl ((elemReads_iff hEx hl).mpr (Or.inr ⟨j, ps, hj, hp, hall, hr'⟩))
      · exact Or.inr (h1 r hr')
    · have := Lemma.Ir.Gets.length_eq hk
      simp only [List.length_cons, List.length_append, listReads, List.flatMap_cons] at h2 ⊢
      omega
  | t :: ts, _, _, .none hf hn hr, hlk, hin => by
    have hcons : ∀ r, r ∈ listReads w.ctx.prog (repOf R) (t :: ts) ↔
        r ∈ elemReads w.ctx.prog (repOf R) t ∨ r ∈ listReads w.ctx.prog (repOf R) ts := by
      intro r; simp [listReads]
    obtain ⟨h1, h2⟩ := fixed_keys hM hr (fun t' ht' => hlk t' (List.mem_cons_of_mem _ ht'))
      fun r hr' => hin r ((hcons r).mpr (Or.inr hr'))
    have hrt := Lemma.Ir.QuerySimStepList.forces_reads hf
    subst hrt
    refine ⟨fun r hr' => (hcons r).mpr ?_, ?_⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact Or.inl (List.mem_append_left _ hr')
      · exact Or.inr (h1 r hr')
    · simp only [List.length_cons, listReads, List.flatMap_cons, List.length_append] at h2 ⊢
      omega

omit F0 hgd in
/-- The value of a witness of the list place is one it may have. -/
theorem fixed_list {v : Value}
    (h : Outcome.val v ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .pass) : Late.MayOut w ⟨Φ, l⟩ (.val v) := by
  obtain ⟨x', hx', -, hv⟩ := witness_real (hEx _ K.listIn) w.ctx .pass h
  rw [hv v rfl] at hx'
  exact hx'

/-- **Every read of a step over witnesses that has the entries fixed is given.** -/
theorem keyed_wit_reads (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    (hM : ExtOf F M) {rs : List Place} {o : Outcome} (hs : Lemma.Ir.Step w.ctx M ⟨Φ, x⟩ rs o)
    {k : Nat} {q : Place} (hq : rs[k]? = some q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → ∀ y, M r = some y →
      y ∈ witnesses w.ctx r (R r).rep .pass) : q ∈ gv := by
  rcases (keyed_step_iff hx).mp hs with ⟨v, ts, rk, os, h1, h2, h3, -, rfl⟩ | ⟨-, -, rfl⟩
  · cases k with
    | zero => cases hq; exact K.listIn
    | succ k =>
      have hv := fixed_list hEx K (hpre 0 (Nat.succ_pos k) _ rfl _ h1)
      have hlk := K.looked v ts hv h2
      obtain ⟨e, he, rfl⟩ := K.places v ts hv h2 q ((fixed_keys F0 hEx hgd K hM h3 hlk
        (K.places v ts hv h2)).1 q (List.mem_of_getElem? (by simpa using hq)))
      exact K.given e he
  · cases k with
    | zero => cases hq; exact K.listIn
    | succ k => simp at hq

/-- The outcomes read by a step over witnesses that has the entries fixed have room. -/
theorem keyed_room {M : Memo} (hM : ExtOf F M)
    (hW : ∀ y, M ⟨Φ, l⟩ = some y → y ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .pass) {v : Value}
    {ts : List Thunk} {rk : List Place} {os : List Outcome} (h1 : M ⟨Φ, l⟩ = some (.val v))
    (h2 : v.asList? = some ts) (h3 : Keys w.ctx M ts rk os) : os.length ≤ heapRoom := by
  have hv := fixed_list hEx K (hW _ h1)
  exact (fixed_keys F0 hEx hgd K hM h3 (K.looked v ts hv h2) (K.places v ts hv h2)).2.trans
    (K.room v ts hv h2)

/-- **A step over witnesses that has the entries fixed is a run of the abstract step** that reads the
same places and gives an outcome of its class. -/
theorem keyed_wit_real (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    (hM : ExtOf F M) {rs : List Place} {o : Outcome} (hs : Lemma.Ir.Step w.ctx M ⟨Φ, x⟩ rs o)
    (hW : WitMemo w.ctx R .pass rs M) :
    ∃ M' o', Late.AStep w M' ⟨Φ, x⟩ rs o' ∧ Valid w M' rs ∧ WCov o o' := by
  have hgiven : ∀ r ∈ rs, r ∈ gv := fun r hr => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    exact keyed_wit_reads F0 hEx hgd K hx hM hs hk
      fun j _ r' hr' => hW r' (List.mem_of_getElem? hr')
  obtain ⟨M', hV, hC, -⟩ := real_memo w.ctx R .pass hW fun ρ hρ => hEx ρ (hgiven ρ hρ)
  rcases (keyed_step_iff hx).mp hs with ⟨v, ts, rk, os, h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain ⟨v', hv', hcv, -⟩ := hC _ List.mem_cons_self _ h1
    have hvm := hV _ List.mem_cons_self _ hv'
    have hl := fixed_list hEx K (hW _ List.mem_cons_self _ h1)
    cases pinned F0 (hgd _ K.listIn) K.list hl hvm
    obtain ⟨os', h3', hco⟩ := keys_mcov hC h3 fun r h => List.mem_cons_of_mem _ h
    have hKW := keysW_of_keys h3' (Lemma.Ir.QueryDepthW.Family.valid_sub hV fun r h => List.mem_cons_of_mem _ h)
    have hnp : ∀ y ∈ os', ¬ y.HasPresent := by
      intro y hy hp
      obtain ⟨t, ht, r, hr, hry⟩ := keysW_mem_noValue hKW y hy (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)
      have hlk := K.looked v ts hl h2
      obtain ⟨e, he, rfl⟩ := K.places v ts hl h2 r
        (mem_listReads.mpr ⟨t, ht, (elemReads_iff hEx (hlk t ht).1).mpr hr⟩)
      exact K.absent e he ⟨y, hry, hp⟩
    obtain ⟨o', ho', hoo⟩ := strict_cov_np hco hnp h4
    exact ⟨M', o', keyed_aStep hx ((keyed_step_iff hx).mpr
      (Or.inl ⟨v, ts, rk, os', hv', h2, h3', ho', rfl⟩)) fun hc => absurd (F0.changes _ hc.2) K.list,
      hV, hoo⟩
  · obtain ⟨o', ho', hco, -⟩ := hC _ List.mem_cons_self _ h1
    exact ⟨M', o', keyed_aStep hx ((keyed_step_iff hx).mpr
      (Or.inr ⟨ho', wcov_noValue hco h2, rfl⟩)) fun hc => absurd (F0.changes _ hc.2) K.list, hV, hco⟩

/-- **A run of the abstract step is a step over witnesses that has the entries fixed**, of the same
reads and of the same class. -/
theorem keyed_real_wit (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {M : Memo}
    {rs : List Place} {o : Outcome} (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    ∃ M' o', ExtOf F M' ∧ WitMemo w.ctx R .pass rs M' ∧ (∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) ∧
      Lemma.Ir.Step w.ctx M' ⟨Φ, x⟩ rs o' ∧ WCov o o' := by
  classical
  obtain ⟨ol, hol⟩ : ∃ ol, Late.MayOut w ⟨Φ, l⟩ ol := by
    rcases keyed_runs hx hA hV with ⟨v, _, _, _, h1, -⟩ | ⟨h1, -⟩ <;> exact ⟨_, h1⟩
  obtain ⟨y, hy, hcy, -⟩ := witness_cover (hEx _ K.listIn) hol .pass (fun h => by cases h) w.ctx
  -- the entries fixed, and the witness at the list place
  let M' : Memo := fun ρ => match Memo.ofEntries F ρ with
    | some z => some z
    | none => if ρ = ⟨Φ, l⟩ then some y else none
  have hM' : ExtOf F M' := fun ρ z hz => by simp only [M', hz]
  have hl' : ∃ z, M' ⟨Φ, l⟩ = some z ∧ z ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .pass ∧
      ∀ o, Late.MayOut w ⟨Φ, l⟩ o → WCov o z := by
    cases hF : Memo.ofEntries F ⟨Φ, l⟩ with
    | some z =>
      obtain ⟨e, he, hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hF
      exact fixed_at F0 hEx hgd K hM' ⟨e, he, hp⟩
    | none =>
      refine ⟨y, by simp only [M', hF, ↓reduceIte], hy, fun o ho => ?_⟩
      rw [pinned F0 (hgd _ K.listIn) K.list ho hol]
      exact hcy
  obtain ⟨z, hz, hzw, hzc⟩ := hl'
  have hzr : ∀ rk : List Place, (∀ r ∈ rk, ∃ e ∈ F, e.place = r) →
      WitMemo w.ctx R .pass (⟨Φ, l⟩ :: rk) M' := by
    intro rk hrk ρ hρ u hu
    rcases List.mem_cons.mp hρ with rfl | hρ
    · rw [hz] at hu
      cases hu
      exact hzw
    · obtain ⟨u', hu', hw', -⟩ := fixed_at F0 hEx hgd K hM' (hrk ρ hρ)
      rw [hu] at hu'
      cases hu'
      exact hw'
  rcases keyed_runs hx hA hV with ⟨v, ts, rk, os, h1, h2, h3, h4, rfl⟩ | ⟨h1, h2, rfl⟩
  · have hlk := K.looked v ts h1 h2
    have hrk : ∀ r ∈ rk, ∃ e ∈ F, e.place = r := fun r hr => by
      obtain ⟨-, t, ht, hra⟩ := (keysW_reads ts r).mp ⟨rk, os, h3, hr⟩
      exact K.places v ts h1 h2 r
        (mem_listReads.mpr ⟨t, ht, (elemReads_iff hEx (hlk t ht).1).mpr hra⟩)
    obtain ⟨os', h3', hco⟩ := keysW_mcov h3 fun r hr => by
      obtain ⟨u, hu, -, hc⟩ := fixed_at F0 hEx hgd K hM' (hrk r hr)
      exact ⟨u, hu, hc⟩
    have hnp : ∀ u ∈ os', ¬ u.HasPresent := by
      intro u hu hp
      obtain ⟨r, hr, hru⟩ := keys_mem_noValue h3' u hu (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)
      obtain ⟨e, he, rfl⟩ := hrk r hr
      obtain ⟨p, hp'⟩ := Lemma.Ir.AbsStep.witness_present_top
        (hzr rk hrk _ (List.mem_cons_of_mem _ hr) u hru) hp
      exact K.absent e he ((hEx _ (K.given e he)).top.mp ⟨p, hp'⟩)
    obtain ⟨o', ho', hoo⟩ := strict_cov_np hco hnp h4
    have hzv : z = .val v := by
      cases hzc _ h1 with
      | same => rfl
      | present _ hp =>
        obtain ⟨p, hp'⟩ := Lemma.Ir.AbsStep.witness_present_top hzw hp
        exact absurd ((hEx _ K.listIn).top.mp ⟨p, hp'⟩) K.list
      | final hn => exact absurd rfl (hn v)
    subst hzv
    refine ⟨M', o', hM', hzr rk hrk, fun ρ hρ => ?_, (keyed_step_iff hx).mpr
      (Or.inl ⟨v, ts, rk, os', hz, h2, h3', ho', rfl⟩), hoo⟩
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hEx _ K.listIn
    · obtain ⟨e, he, rfl⟩ := hrk ρ hρ
      exact hEx _ (K.given e he)
  · have hc := hzc _ h1
    refine ⟨M', z, hM', hzr [] (by simp), fun ρ hρ => ?_, (keyed_step_iff hx).mpr
      (Or.inr ⟨hz, wcov_noValue hc h2, rfl⟩), hc⟩
    cases List.mem_singleton.mp hρ
    exact hEx _ K.listIn

/-- **What the search gathers is exact** for the closure of the outcomes of the abstract step. -/
theorem keyed_wit_exact (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {a : ARep}
    (ha : Exact (Clo (WitOutF w R .pass F ⟨Φ, x⟩)) a) : Exact (Clo (StepOut w ⟨Φ, x⟩)) a := by
  refine exact_transfer ha ?_ ?_
  · rintro o ⟨-, M, rs, hM, hW, -, hs⟩
    obtain ⟨M', o', h1, h2, h3⟩ := keyed_wit_real F0 hEx hgd K hx hM hs (witF_all K.fix hM hW)
    exact ⟨o', ⟨M', rs, h1, h2⟩, h3⟩
  · rintro o ⟨M, rs, hA, hV⟩
    obtain ⟨M', o', h1, h2, h3, h4, h5⟩ := keyed_real_wit F0 hEx hgd K hx hA hV
    exact ⟨o', ⟨listOp_notElement (keyed_listOf hx), M', rs, h1, fun ρ hρ _ => h2 ρ hρ,
      fun ρ hρ _ => h3 ρ hρ, h4⟩, h5⟩

/-- **The places the search gathers** are those that the abstract step reads. -/
theorem keyed_wit_read (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (ρ : Place) : WitReadF w R .pass F ⟨Φ, x⟩ ρ ↔
      ∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨-, M, rs, o, hM, hW, -, hs, hρ⟩
    obtain ⟨M', o', h1, h2, -⟩ := keyed_wit_real F0 hEx hgd K hx hM hs (witF_all K.fix hM hW)
    exact ⟨M', rs, o', h1, h2, hρ⟩
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    obtain ⟨M', o', h1, h2, h3, h4, -⟩ := keyed_real_wit F0 hEx hgd K hx hA hV
    exact ⟨listOp_notElement (keyed_listOf hx), M', rs, o', h1, fun ρ hρ _ => h2 ρ hρ,
      fun ρ hρ _ => h3 ρ hρ, h4, hρ⟩

end Fix

end Lemma.Link.QueryLists
