module
public import Proofs.Query.RoomCountCntVisits

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 4: **the count of a form from the counts of
its parts**, the forms whose elements are those of their parts.

- `cntOK_list`: the elements of `list es` are its items, each pending in the frame;
- `cntOK_append`: the elements of `append a b` are those of `a` and of `b`;
- `cntOK_sub`: the elements of `filter`, `sort`, `top` and `index` are those of their list, and the
  instances that `index` makes rows of are instances of elements of its list;
- `cntOK_violate`, `cntOK_sizeOf`: no instance and no element.

A supplied ready value that is no instance (`SupScalar`) counts in none of `ei`, `el` and `ee`. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Tools -/

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem supScalar_tInst {t : Thunk} (h : SupScalar t) : ∀ j, j ∉ TInst w t := by
  intro j hj
  obtain ⟨x, rfl, hx⟩ := h
  exact hx j (tInst_ready j hj)

/-- A count bounds no more than the sets it bounds: an instance of an element makes `ee` positive. -/
theorem ee_pos {π : Place} {k : Cnt} (h : CntB w π k) {t : Thunk} (ht : ElemFrom w π t)
    {j : Instance} (hj : j ∈ TInst w t) : 1 ≤ k.ee := by
  obtain ⟨s, hs, hc⟩ := h.ee t ht
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨j, hs j hj⟩) hc

/-- **One part**: a place with no instance whose elements are those of `ρ`, supplied ready values
that are no instance, or ready instances that elements of `ρ` force to. -/
theorem cntB_sub {π ρ : Place} {k : Cnt} (h : CntB w ρ k) (hi : ∀ j, ¬ MayOut w π (.val (.inst j)))
    (he : ∀ t, ElemFrom w π t → ElemFrom w ρ t ∨ SupScalar t ∨
      ∃ r t', t = .ready (.inst r) ∧ ElemFrom w ρ t' ∧ ForceOut w t' (.val (.inst r)))
    (v fa fe : Nat) : CntB w π ⟨v, k.ei, k.el, fa, k.ee, fe⟩ := by
  refine ⟨AtMost.none (fun j hj => hi j hj) _, h.ei.mono (fun j hj => ?_) le_rfl,
    h.el.mono (fun σ hσ => ?_) le_rfl, fun t ht => ?_⟩
  · obtain ⟨t, ht, hf⟩ := hj
    rcases he t ht with h1 | h1 | ⟨r, t', rfl, h2, h3⟩
    · exact ⟨t, h1, hf⟩
    · exact absurd hf (supScalar_tInst h1 j)
    · have := tInst_ready j hf
      cases this
      exact ⟨t', h2, h3⟩
  · rcases he _ hσ with h1 | ⟨x, h1, -⟩ | ⟨r, t', h1, -⟩
    · exact h1
    · cases h1
    · cases h1
  · rcases he t ht with h1 | h1 | ⟨r, t', rfl, h2, h3⟩
    · exact h.ee t h1
    · exact AtMost.none (fun j hj => supScalar_tInst h1 j hj) _
    · exact tInst_ready_le.mono (fun _ h => h) (ee_pos (k := k) h h2 h3)

/-- **Two parts**: a place with no instance whose elements are those of `ρ₁` or of `ρ₂`, or supplied
ready values that are no instance. -/
theorem cntB_sub2 {π ρ₁ ρ₂ : Place} {k₁ k₂ : Cnt} (h₁ : CntB w ρ₁ k₁) (h₂ : CntB w ρ₂ k₂)
    (hi : ∀ j, ¬ MayOut w π (.val (.inst j)))
    (he : ∀ t, ElemFrom w π t → ElemFrom w ρ₁ t ∨ ElemFrom w ρ₂ t ∨ SupScalar t)
    (v fa fe : Nat) : CntB w π ⟨v, k₁.ei + k₂.ei, k₁.el + k₂.el, fa, max k₁.ee k₂.ee, fe⟩ := by
  refine ⟨AtMost.none (fun j hj => hi j hj) _, AtMost.of_or h₁.ei h₂.ei fun j hj => ?_,
    AtMost.of_or h₁.el h₂.el fun σ hσ => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hf⟩ := hj
    rcases he t ht with h1 | h1 | h1
    · exact Or.inl ⟨t, h1, hf⟩
    · exact Or.inr ⟨t, h1, hf⟩
    · exact absurd hf (supScalar_tInst h1 j)
  · rcases he _ hσ with h1 | h1 | ⟨x, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · cases h1
  · rcases he t ht with h1 | h1 | h1
    · exact (h₁.ee t h1).mono (fun _ h => h) (le_max_left _ _)
    · exact (h₂.ee t h1).mono (fun _ h => h) (le_max_right _ _)
    · exact AtMost.none (fun j hj => supScalar_tInst h1 j hj) _

/-! ## `list` -/

/-- The elements of `list es`: its items, pending in the frame. -/
theorem list_elems (F : FamWorld w A L) {Φ : Frame} {es : List Expr} {ty : Elem}
    (hg : GoodP w A ⟨Φ, .list es ty⟩) {t : Thunk} (h : ElemFrom w ⟨Φ, .list es ty⟩ t) :
    (∃ e ∈ es, t = .pending e Φ) ∨ SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf _ => simp [Place.Flows] at hf
  · cases hG
  · cases h'
  · exact Or.inr hS
  · cases hL with
    | lst he => exact Or.inl ⟨_, he, rfl⟩
  · cases h'

/-- **`list es`**: no instance; the instances of its elements are those of its items, as many
elements as items, each of the instances of one item; its own place as its one family, and the
place of an element is an item, with the families of its count. -/
theorem cntOK_list (F : FamWorld w A L) {Φ : Frame} {es : List Expr} {ty : Elem}
    (hg : GoodP w A ⟨Φ, .list es ty⟩) (K : Nat → Cnt)
    (hk : ∀ i e, es[i]? = some e → CntOK w ⟨Φ, e⟩ (K i)) :
    CntOK w ⟨Φ, .list es ty⟩ ⟨1, ((List.range es.length).map fun i => (K i).v).sum, es.length, 1,
      ((List.range es.length).map fun i => (K i).v).foldr max 0,
      ((List.range es.length).map fun i => (K i).fa).foldr max 0⟩ := by
  have hidx : ∀ e ∈ es, ∃ i ∈ List.range es.length, es[i]? = some e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨i, List.mem_range.mpr hi, List.getElem?_eq_getElem hi⟩
  refine ⟨⟨AtMost.none (fun j hj => listExpr_noInst F.hyp hg trivial j hj) _, ?_, ?_, ?_⟩,
    visits_list hk, fun _ _ _ => le_rfl,
    fun _ hR _ ha => fams_self hR ha (noFam_famStep trivial), ?_⟩
  · refine (AtMost.list (List.range es.length)
      (fun i => {j | ∃ e, es[i]? = some e ∧ j ∈ InstS w ⟨Φ, e⟩}) (fun i => (K i).v)
      fun i _ => ?_).mono (fun j hj => ?_) le_rfl
    · by_cases hi : ∃ e, es[i]? = some e
      · obtain ⟨e, he⟩ := hi
        refine (hk i e he).v.mono (fun j hj => ?_) le_rfl
        obtain ⟨e', he', hj⟩ := hj
        rw [he] at he'
        cases he'
        exact hj
      · exact AtMost.none (fun j hj => by obtain ⟨e, he, -⟩ := hj; exact hi ⟨e, he⟩) _
    · obtain ⟨t, ht, hf⟩ := hj
      rcases list_elems F hg ht with ⟨e, he, rfl⟩ | hS
      · obtain ⟨i, hi, hei⟩ := hidx e he
        exact ⟨i, hi, e, hei, by rw [← tInst_pending]; exact hf⟩
      · exact absurd hf (supScalar_tInst hS j)
  · refine (AtMost.list (List.range es.length)
      (fun i => {σ | ∃ e, es[i]? = some e ∧ σ = ⟨Φ, e⟩}) (fun _ => 1)
      fun i _ => AtMost.sub_one ?_).mono (fun σ hσ => ?_) (by simp)
    · intro x hx y hy
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨e', he', rfl⟩ := hy
      rw [he] at he'
      cases he'
      rfl
    · rcases list_elems F hg hσ with ⟨e, he, h1⟩ | ⟨x, h1, -⟩
      · obtain ⟨i, hi, hei⟩ := hidx e he
        simp only [Thunk.pending.injEq] at h1
        obtain ⟨h2, h3⟩ := h1
        exact ⟨i, hi, e, hei, by rw [← h2, ← h3]⟩
      · cases h1
  · intro t ht
    rcases list_elems F hg ht with ⟨e, he, rfl⟩ | hS
    · obtain ⟨i, hi, hei⟩ := hidx e he
      rw [tInst_pending]
      exact (hk i e hei).v.mono (fun _ h => h)
        (le_foldr_max (List.mem_map.mpr ⟨i, hi, rfl⟩))
    · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
  · intro rec hR ρ hρ b hb
    rcases list_elems F hg hρ with ⟨e, he, h1⟩ | ⟨x, h1, -⟩
    · obtain ⟨i, hi, hei⟩ := hidx e he
      obtain ⟨Ψ, x⟩ := ρ
      simp only [Thunk.pending.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ((hk i _ hei).fa rec hR b hb).mono (fun _ h => h)
        (le_foldr_max (List.mem_map.mpr ⟨i, hi, rfl⟩))
    · cases h1

/-! ## `append` -/

theorem append_elems (F : FamWorld w A L) {Φ : Frame} {a b : Expr}
    (hg : GoodP w A ⟨Φ, .append a b⟩) {t : Thunk} (h : ElemFrom w ⟨Φ, .append a b⟩ t) :
    ElemFrom w ⟨Φ, a⟩ t ∨ ElemFrom w ⟨Φ, b⟩ t ∨ SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf ht =>
      simp only [Place.Flows] at hf
      rcases hf with rfl | rfl
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
  · cases hG
  · cases h'
  · exact Or.inr (Or.inr hS)
  · cases hL
  · cases h'

/-- **`append a b`**: the elements of both; its own place and the families of both. -/
theorem cntOK_append (F : FamWorld w A L) {Φ : Frame} {a b : Expr}
    (hg : GoodP w A ⟨Φ, .append a b⟩) {k₁ k₂ : Cnt} (h₁ : CntOK w ⟨Φ, a⟩ k₁)
    (h₂ : CntOK w ⟨Φ, b⟩ k₂) :
    CntOK w ⟨Φ, .append a b⟩
      ⟨1, k₁.ei + k₂.ei, k₁.el + k₂.el, k₁.fa + k₂.fa + 1, max k₁.ee k₂.ee, max k₁.fe k₂.fe⟩ := by
  refine ⟨cntB_sub2 h₁.toCntB h₂.toCntB (listExpr_noInst F.hyp hg trivial)
    (fun _ ht => append_elems F hg ht) 1 _ _, visits_append h₁.visits h₂.visits, fun _ _ _ => le_rfl, ?_, ?_⟩
  · intro rec hR x hx
    refine fams_le (G := {ρ | ρ ∈ {y | y = ⟨Φ, a⟩} ∨ ρ ∈ {y | y = ⟨Φ, b⟩}}) hR hx (fun ρ hρ => ?_)
      (fun f => famU_union (famU_one (h₁.fa rec hR)) (famU_one (h₂.fa rec hR)))
    have hf := (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).2
    simp only [Place.Flows] at hf
    exact hf
  · intro rec hR ρ hρ c hc
    rcases append_elems F hg hρ with h | h | ⟨x, h, -⟩
    · exact (h₁.fe rec hR ρ h c hc).mono (fun _ h => h) (le_max_left _ _)
    · exact (h₂.fe rec hR ρ h c hc).mono (fun _ h => h) (le_max_right _ _)
    · cases h

/-! ## `filter`, `sort`, `top`, `index` -/

/-- The forms whose elements are those of their list: `filter`, `sort`, `top`, `index`. -/
def SubOf : Expr → Option Expr
  | .filter l _ => some l
  | .sort l _ _ => some l
  | .top l _ => some l
  | .index l => some l
  | _ => none

theorem subOf_list {x l : Expr} (hx : SubOf x = some l) : ListExpr x := by
  cases x <;> simp [SubOf] at hx <;> trivial

theorem sub_elems (F : FamWorld w A L) {Φ : Frame} {x l : Expr} (hx : SubOf x = some l)
    (hg : GoodP w A ⟨Φ, x⟩) {t : Thunk} (h : ElemFrom w ⟨Φ, x⟩ t) :
    ElemFrom w ⟨Φ, l⟩ t ∨ SupScalar t ∨
      ∃ r t', t = .ready (.inst r) ∧ ElemFrom w ⟨Φ, l⟩ t' ∧ ForceOut w t' (.val (.inst r)) := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨Φ', l', t', r, h', ht', -, hl, hf⟩ |
      hS | hL | ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf ht =>
      cases x <;> simp only [SubOf, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
        simp only [Place.Flows] at hf <;> subst hf <;> exact Or.inl ht
    | member => simp [SubOf] at hx
    | fallback => simp [SubOf] at hx
  · cases x <;> simp [SubOf] at hx <;> cases hG
  · simp only [Place.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [SubOf, Option.some.injEq] at hx
    subst hx
    exact Or.inr (Or.inr ⟨r, t', ht', hl, hf⟩)
  · exact Or.inr (Or.inl hS)
  · cases x <;> simp [SubOf] at hx <;> cases hL
  · simp only [Place.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    simp [SubOf] at hx

/-- **`filter`, `sort`, `top`, `index`**: the elements of their list; its own place and the
families of its list. -/
theorem cntOK_subOf (F : FamWorld w A L) {Φ : Frame} {x l : Expr} (hx : SubOf x = some l)
    (hg : GoodP w A ⟨Φ, x⟩) {k : Cnt} (h : CntOK w ⟨Φ, l⟩ k) :
    CntOK w ⟨Φ, x⟩ ⟨1, k.ei, k.el, k.fa + 1, k.ee, k.fe⟩ := by
  refine ⟨cntB_sub h.toCntB (listExpr_noInst F.hyp hg (subOf_list hx))
    (fun _ ht => sub_elems F hx hg ht) 1 _ _, ?_, fun _ _ _ => le_rfl, ?_, ?_⟩
  · intro ts out
    cases x <;> simp only [SubOf, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
      obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp) <;>
      cases step
    all_goals try (rename_i hio; exact (no_keyed_list hio).elim)
    all_goals rename_i hs; cases hs
    all_goals try (rename_i hn hl; exact absurd rfl (hn _))
    case filter =>
      rename_i hvl get hl hfo
      obtain ⟨vs,-,hf⟩ := strict_val_of hfo
      cases hf
      exact (visits_keep ..).trans (h.visits.of_list (valid _ List.mem_cons_self _ (by assumption)) hvl)
    case sort =>
      rename_i hvl get hl hfo
      obtain ⟨vs,-,hf⟩ := strict_val_of hfo
      cases hf
      exact (visits_sort ..).trans (h.visits.of_list (valid _ List.mem_cons_self _ (by assumption)) hvl)
    case index => rename_i hio; exact (no_keyed_list hio).elim
    case top =>
      rename_i get strict
      obtain ⟨x,y,rfl,mx,my⟩ := gets_pair get
      obtain ⟨vs,vals,hf⟩ := strict_val_of strict
      obtain ⟨v,u,rfl,rfl,rfl⟩ := mapM_pair vals
      obtain ⟨a,q,xs,n,eq,ha,he⟩ := QuerySimStepStrict.topOut_inv hf
      cases eq; cases he
      exact ((List.take_sublist n xs).map (pendingVisits w)).sum_le_sum (fun _ _ => Nat.zero_le _)
        |>.trans (h.visits.of_list (valid _ (by simp) _ mx) ha)
  · intro rec hR a ha
    refine fams_le (G := {y | y = ⟨Φ, l⟩}) hR ha (fun ρ hρ => ?_) (fun f => famU_one (h.fa rec hR))
    cases x <;> simp only [SubOf, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
      have hf := (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).2 <;>
      simp only [Place.Flows] at hf <;> exact hf
  · intro rec hR ρ hρ c hc
    rcases sub_elems F hx hg hρ with h1 | ⟨y, h1, -⟩ | ⟨r, t', h1, -⟩
    · exact h.fe rec hR ρ h1 c hc
    · cases h1
    · cases h1

/-! ## `violate` and the size of a unit -/

/-- **`violate`**: no value that is no rigid one, so no instance and no element. -/
theorem cntOK_violate {Φ : Frame} {g : Nat} {es : List Expr} {ty : Ty} {k : Cnt} (hv1 : 1 ≤ k.v)
    (hfa : 1 ≤ k.fa) : CntOK w ⟨Φ, .violate g es ty⟩ k := by
  have hv : ∀ v, MayOut w ⟨Φ, .violate g es ty⟩ (.val v) → v.Rigid := by
    intro v h
    generalize ho : (Outcome.val v) = o at h
    cases h with
    | step hA =>
      cases hA with
      | step hs =>
        cases hs with
        | violate _ hvo =>
          subst ho
          obtain ⟨vs, -, hf⟩ := strict_val_of hvo
          exact absurd (Option.some.inj hf) (raise_not_val _ _ _ v)
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | free _ _ hv => exact hv v ho.symm
    | split _ _ _ hv => exact hv v ho.symm
    | unknown _ hv => exact hv v ho.symm
    | pick hx => simp [Expr.picksFrom?] at hx
    | pickFree _ _ _ hv => exact hv v ho.symm
    | changing _ _ hv => exact hv v ho.symm
  refine CntOK.none (fun j h => inst_nr j (hv _ h)) (fun t h => ?_) (noFam_famStep trivial) hv1 hfa
  cases h with
  | list hm hv' => exact absurd hv' (by rw [(hv _ hm).asList_none]; simp)
  | pass _ hf => simp [Place.Flows] at hf
  | picked hx => simp [Expr.picksFrom?] at hx

theorem sizeOut_num {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (h : sizeOut c Φ m u oe = some (.val v)) : numOf v ≠ none := by
  cases oe with
  | violation => simp [sizeOut] at h
  | val x =>
    cases hq : numOf x with
    | none => simp [sizeOut, hq] at h
    | some q =>
      simp only [sizeOut, hq] at h
      split_ifs at h
      · exact absurd (Option.some.inj h) (raise_not_val _ _ _ v)
      · cases h
        rw [hq]
        simp

/-- **The size of a unit**: a number, so no instance and no element. -/
theorem cntB_sizeOf {Φ : Frame} {m u : Nat} (k : Cnt) : CntB w ⟨Φ, .sizeOf m u⟩ k := by
  have hv : ∀ v, MayOut w ⟨Φ, .sizeOf m u⟩ (.val v) → v.Rigid ∨ numOf v ≠ none := by
    intro v h
    generalize ho : (Outcome.val v) = o at h
    cases h with
    | step hA =>
      cases hA with
      | step hs =>
        cases hs with
        | sizeOf _ _ _ _ hso =>
          subst ho
          exact Or.inr (sizeOut_num hso)
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | free _ _ hv => exact Or.inl (hv v ho.symm)
    | split _ _ _ hv => exact Or.inl (hv v ho.symm)
    | unknown _ hv => exact Or.inl (hv v ho.symm)
    | pick hx => simp [Expr.picksFrom?] at hx
    | pickFree _ _ _ hv => exact Or.inl (hv v ho.symm)
    | changing _ _ hv => exact Or.inl (hv v ho.symm)
  refine CntB.none (fun j h => ?_) (fun t h => ?_) k
  · rcases hv _ h with h1 | h1
    · exact inst_nr j h1
    · exact h1 rfl
  · cases h with
    | list hm hv' ht =>
      rcases hv _ hm with h1 | h1
      · exact absurd hv' (by rw [h1.asList_none]; simp)
      · rename_i v ts
        cases v <;> simp_all [numOf, Value.asList?]
    | pass _ hf => simp [Place.Flows] at hf
    | picked hx => simp [Expr.picksFrom?] at hx

/-- **The size of a unit**: a number; its own place as its one family. -/
theorem cntOK_sizeOf {Φ : Frame} {m u : Nat} {k : Cnt} (hv : 1 ≤ k.v) (hfa : 1 ≤ k.fa) :
    CntOK w ⟨Φ, .sizeOf m u⟩ k :=
  by
    have empty : ∀ ρ, ρ ∉ ElemPl w ⟨Φ, .sizeOf m u⟩ := by
      intro ρ h
      obtain ⟨s, hs, hc⟩ := (cntB_sizeOf (w := w) (Φ := Φ) (m := m) (u := u) Cnt.zero).el
      have : s = ∅ := Finset.card_eq_zero.mp (by simpa [Cnt.zero] using hc)
      subst this
      simpa using hs ρ h
    exact ⟨cntB_sizeOf k, pending_empty empty, fun _ _ _ => hv,
      fun _ hR _ ha => (fams_self hR ha (noFam_famStep trivial)).mono (fun _ h => h) hfa,
      fun _ _ ρ hρ => absurd hρ (empty ρ)⟩

end Lemma.Link.RoomCount.CntS
