module

public import Proofs.Query.RustSearchErrRead
public import Proofs.Query.RustLists1BodySpec

/-! Part EP of goal 5, run 3: **the error reads of the list operators** (`astep/lists.rs`), as
`AStepErrPost` (part OE).

Each place a rule of a list operator reports (the error, and the places added to `more`) is read by
a step of the rule after outcomes of the world (`AStepReadIf`), or is demanded at once (the list of
an operator whose list may change, `MayRead'.listOf`):

- `find` (`find_readA`, `find_readB`): a condition after the list and conditions that may be
  `false` (`finds_false_prefix`); a forced element place after the list, conditions that may be
  `false` and a condition that may be `true`;
- `any`, `all` (`junction_read`): a condition after the list and conditions that may be another
  outcome than the absorbing boolean (`gj_prefix`);
- `filter`, `sort`, `sum`, `product` (`ew_readIf`): every element place, the error and the places
  `need_in_order` adds to `more` after it: under the condition of `AStepReadIf` each element place
  before it has an outcome (by induction, `ew_readAt`);
- `overErr_errPost`: the error of `over_list`; `bodyErr_errPost`: the error of `body_operator`
  (the list, read first; the search of `map`; `over_list`); `endErr_errPost`: the error of `end`
  (the list; the search; a pending end element, read after the list). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Ir.Decide
open Lemma.Link.QuerySearch Lemma.Link.QueryAStep Lemma.Ir.OutcomeReach Lemma.Ir.Demand
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

section

variable {w : World} {Φ : Ir.Frame} {l e x : Expr} {v : Value} {ts : List Thunk}

/-! ## Small facts -/

/-- One place reported, nothing added to `more`. -/
theorem errPost_one {nodes : List ir.program.Node} {π : Place} {heap' : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place} {σ : Place}
    (hq : PlaceRep nodes heap' q σ) (h : Demands w π σ ∨ (¬ π.IsElement ∧
      (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) ∧ AStepReadIf w π σ)) :
    AStepErrPost nodes w π heap' more more q :=
  ⟨σ, [], hq, by simp, fun σ' hσ' => by
    simp only [List.mem_singleton] at hσ'
    subst hσ'
    exact h⟩

theorem prefix_getElem? {l₁ l₂ : List Place} (h : l₁ <+: l₂) {k : Nat} {a : Place}
    (hk : l₁[k]? = some a) : l₂[k]? = some a := by
  obtain ⟨t, rfl⟩ := h
  have hl : k < l₁.length := (List.getElem?_eq_some_iff.mp hk).1
  rw [List.getElem?_append_left hl, hk]

theorem getElem?_ne_of_nodup {l : List Place} (hnd : l.Nodup) {i j : Nat} {a b : Place}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  intro hab
  subst hab
  have h1 := (List.getElem?_eq_some_iff.mp hi)
  have h2 := (List.getElem?_eq_some_iff.mp hj)
  obtain ⟨hi', hia⟩ := h1
  obtain ⟨hj', hjb⟩ := h2
  exact hij ((List.Nodup.getElem_inj_iff hnd).mp (hia.trans hjb.symm))

theorem not_mem_take_of_nodup {l : List Place} (hnd : l.Nodup) {k : Nat} {a : Place}
    (hk : l[k]? = some a) : a ∉ l.take k := by
  intro hm
  obtain ⟨j, hj, hr⟩ := mem_take_getElem? hm
  exact getElem?_ne_of_nodup hnd hr hk (by omega) rfl

/-- The list of a list operator given, pinned to `v`. -/
theorem body_hc {w : World} {x l e : Expr} {Φ : Ir.Frame} (hb : x.bodyOp? = some (l, e))
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    ∀ l' b, (⟨Φ, x⟩ : Place).expr.bodyOp? = some (l', b) → ¬ w.Changes ⟨(⟨Φ, x⟩ : Place).frame, l'⟩ := by
  intro l' b h
  rw [hb] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact hch

/-- **The list of a list operator, read first**: demanded when it may change, else read first by a
step of the operator. -/
theorem list_errPost {nodes : List ir.program.Node} {heap' : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place} {lf : Expr}
    (hx : listOf? x = some lf) (hq : PlaceRep nodes heap' q ⟨Φ, lf⟩) :
    AStepErrPost nodes w ⟨Φ, x⟩ heap' more more q := by
  refine errPost_one hq ?_
  by_cases hc : ∃ b, x.bodyOp? = some (lf, b) ∧ w.Changes ⟨Φ, lf⟩
  · obtain ⟨b, hb, hch⟩ := hc
    exact Or.inl (.read (.listOf hb hch))
  · refine Or.inr ⟨listOp_notElement hx, fun l' b hb hch => ?_, AStepErrRead.readIf (ps := [])
      (errRead_head (step_none (M := fun _ => some (finalWitness w.ctx ⟨Φ, lf⟩)) hx rfl
        (finalWitness_noValue w.ctx ⟨Φ, lf⟩)) rfl)⟩
    have hl' : l' = lf := by
      have h1 := bodyOp_listOf hb
      rw [hx] at h1
      exact (Option.some.inj h1).symm
    subst hl'
    exact hc ⟨b, hb, hch⟩

/-! ## `filter`, `sort`, `sum`, `product` -/

/-- **An element place read after element places with outcomes**: the list as `v`, the element
places before it an outcome each, it and the rest a violation, so the strict operation gives a
violation. -/
theorem ew_readAt (hX : EwX x l e) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) {i : Nat} {σ : Place}
    (hσ : (elementPlaces x Φ ts e)[i]? = some σ)
    (hout : ∀ j < i, ∀ ρ, (elementPlaces x Φ ts e)[j]? = some ρ → ∃ o, MayOut w ρ o) :
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M ⟨Φ, x⟩ rs o ∧
      rs[k]? = some σ ∧ ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o' := by
  set πs := elementPlaces x Φ ts e with hπs
  have hnd : πs.Nodup := elementPlaces_nodup x Φ ts e
  have hσl : σ ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces x Φ ts e l (h ▸ List.mem_of_getElem? hσ)
  let fill : Outcome := w.ctx.raise Φ .present
  let g : Place → Outcome := fun r =>
    if r = ⟨Φ, l⟩ then .val v else
    if h : r ≠ σ ∧ ∃ o, MayOut w r o then Classical.choose h.2 else fill
  have hgσ : g σ = fill := by simp [g, hσl]
  have hnall : ¬ (πs.map g).all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall (g σ) (List.mem_map_of_mem (List.mem_of_getElem? hσ))
    rw [hgσ] at this
    simp [fill, Ctx.raise, Outcome.IsVal] at this
  obtain ⟨o, hop, -, -⟩ := (strictLike_strict πs (ewVal w.ctx Φ ts x)).viol (πs.map g) (by simp)
    hnall
  have hM : (fun r => some (g r)) ⟨Φ, l⟩ = some (.val v) := by simp [g]
  have hs : Step w.ctx (fun r => some (g r)) ⟨Φ, x⟩ (⟨Φ, l⟩ :: πs) o :=
    (ew_step hX hv hM _ o).mpr ⟨rfl, _, gets_everywhere g πs, hop⟩
  refine ⟨_, _, o, i + 1, hs, by simpa using hσ, fun j hj r o' hr hM' => ?_⟩
  simp only [Option.some.injEq] at hM'
  subst hM'
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp only [g, ↓reduceIte]
    exact (hpin _).mpr rfl
  · simp only [List.getElem?_cons_succ] at hr
    by_cases hrl : r = ⟨Φ, l⟩
    · subst hrl
      simp only [g, ↓reduceIte]
      exact (hpin _).mpr rfl
    · have hc : r ≠ σ ∧ ∃ o, MayOut w r o :=
        ⟨getElem?_ne_of_nodup hnd hr hσ (by omega), hout j (by omega) r hr⟩
      show MayOut w r (g r)
      simp only [g, hrl, ↓reduceIte]
      split
      · next h => exact Classical.choose_spec h.2
      · next h => exact absurd hc h

/-- **Every element place of `filter`, `sort`, `sum`, `product` is read after outcomes of the
world, when every place the rule reads after outcomes of the world has one** (`AStepReadIf`): by
induction, each element place before it is such a read, so has an outcome. -/
theorem ew_readIf (hX : EwX x l e) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩) {σ : Place}
    (hσ : σ ∈ elementPlaces x Φ ts e) : AStepReadIf w ⟨Φ, x⟩ σ := by
  intro hcond
  set πs := elementPlaces x Φ ts e with hπs
  have he : ¬ (⟨Φ, x⟩ : Place).IsElement :=
    listOp_notElement (bodyOp_listOf (listBody_bodyOp (Or.inl hX)))
  have hc := body_hc (w := w) (Φ := Φ) (listBody_bodyOp (Or.inl hX)) hch
  have hall : ∀ i : Nat, ∀ ρ : Place, πs[i]? = some ρ → ∃ o, MayOut w ρ o := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro ρ hρ
      obtain ⟨M, rs, o, k, hs, hk, hpre⟩ := ew_readAt hX hv hpin hρ (fun j hj ρ' h => ih j hj ρ' h)
      exact hcond ρ ⟨he, hc, M, rs, o, k, hs, hk, hpre⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
  exact ew_readAt hX hv hpin (List.getElem?_eq_getElem hi) (fun j _ ρ h => hall j ρ h)

/-- **The error of `filter`, `sort`, `sum`, `product`**: the places without a set given that they
read in order (`readPrefix`), the first the error and the others added to `more`, each an element
place (`ew_readIf`). -/
theorem ew_errPost {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {more more' : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hX : EwX x l e) (hv : v.asList? = some ts) (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hch : ¬ w.Changes ⟨Φ, l⟩) {miss : List eval.outcome.Place}
    (hmiss : List.Forall₂ (PlaceRep nodes heap') miss
      ((readPrefix gv R (elementPlaces x Φ ts e)).filter fun π => π ∉ gv))
    (hhd : miss.head? = some q) (hm : more'.val = more.val ++ miss.drop 1) :
    AStepErrPost nodes w ⟨Φ, x⟩ heap' more more' q := by
  have he : ¬ (⟨Φ, x⟩ : Place).IsElement :=
    listOp_notElement (bodyOp_listOf (listBody_bodyOp (Or.inl hX)))
  have hc := body_hc (w := w) (Φ := Φ) (listBody_bodyOp (Or.inl hX)) hch
  generalize hF : ((readPrefix gv R (elementPlaces x Φ ts e)).filter fun π => π ∉ gv) = F
    at hmiss
  have hmem : ∀ y ∈ F, y ∈ elementPlaces x Φ ts e := fun y hy => by
    rw [← hF] at hy
    exact mem_of_mem_readPrefix (List.mem_filter.mp hy).1
  cases hmiss with
  | nil => cases hhd
  | @cons q' σ tl σs hq1 htl =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    refine ⟨σ, σs, hq1, by simpa [hm] using htl, fun σ' hσ' => Or.inr ⟨he, hc, ?_⟩⟩
    exact ew_readIf hX hv hpin hch (hmem σ' hσ')

/-! ## `find` -/

/-- Conditions that are `false`, then a tail of `Finds`. -/
theorem finds_false_prefix {c : Ctx} {M : Memo} {op : Expr} {cond : Expr} :
    ∀ (k : Nat) (ts : List Thunk) (s : Nat) {rt : List Place} {o : Outcome},
    (∀ j < k, ∀ ρ, (condPlaces op Φ cond s ts)[j]? = some ρ → M ρ = some (.val (.bool false))) →
    Finds c M op Φ cond (s + k) (ts.drop k) rt o →
    Finds c M op Φ cond s ts ((condPlaces op Φ cond s ts).take k ++ rt) o
  | 0, ts, s, rt, o, _, h => by simpa using h
  | k + 1, [], s, rt, o, _, h => by
    simp only [List.drop_nil] at h
    cases h
    simp [condPlaces]
    exact .nil
  | k + 1, t :: ts, s, rt, o, hf, h => by
    simp only [condPlaces, List.take_succ_cons, List.cons_append]
    refine .isFalse (hf 0 (by omega) _ (by simp [condPlaces])) ?_
    refine finds_false_prefix k ts (s + 1) (fun j hj ρ hρ => hf (j + 1) (by omega) ρ ?_) ?_
    · simpa [condPlaces] using hρ
    · have : s + 1 + k = s + (k + 1) := by omega
      rw [this]
      simpa using h

/-- A condition looked at by `find` comes after conditions that may be `false`. -/
theorem fScan_mayBool {R : Place → ARec} : ∀ {ps : List Place} {k : Nat} {π : Place},
    (fScan R ps)[k]? = some π → ∀ j < k, ∀ ρ, ps[j]? = some ρ → (R ρ).rep.mayBool false = true
  | [], k, π, h => by simp [fScan] at h
  | ρ0 :: ps, k, π, h => by
    intro j hj ρ hρ
    simp only [fScan] at h
    by_cases hb : (R ρ0).rep.mayBool false = true
    · simp only [hb, ↓reduceIte] at h
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
        subst hρ
        exact hb
      · rcases k with _ | k
        · omega
        · exact fScan_mayBool (by simpa using h) j (by omega) ρ (by simpa using hρ)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases k with _ | k
      · omega
      · simp at h

theorem elementPlaces_at {op : Expr} {cond : Expr} {k : Nat} {π : Place}
    (h : (elementPlaces op Φ ts cond)[k]? = some π) :
    ∃ t, ts[k]? = some t ∧ π = ⟨Φ.extend op t (1 + k), cond⟩ := by
  rw [elementPlaces_eq, condPlaces_get] at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨t, ht, rfl⟩

/-- The memo of a run of `find` that reads the conditions before `k` as `false`. -/
noncomputable def findM (Φ : Ir.Frame) (l : Expr) (v : Value) (pre : List Place)
    (extra : Place → Option Outcome) (fill : Place → Outcome) : Memo := fun ρ =>
  if ρ = ⟨Φ, l⟩ then some (.val v) else
  if ρ ∈ pre then some (.val (.bool false)) else
  match extra ρ with
  | some o => some o
  | none => some (fill ρ)

/-- **A condition of `find` looked at** (`fScan`) after conditions given that may be `false`: read
after the list and those conditions, which are outcomes of the world. -/
theorem find_readA {gv : List Place} {R : Place → ARec} (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hv : v.asList? = some ts) (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) {k : Nat} {π : Place}
    (hk : (fScan R (elementPlaces (.find l e) Φ ts e))[k]? = some π)
    (hpre : ∀ ρ ∈ (fScan R (elementPlaces (.find l e) Φ ts e)).take k, ρ ∈ gv) :
    AStepReadIf w ⟨Φ, .find l e⟩ π := by
  intro _
  set πs := elementPlaces (.find l e) Φ ts e with hπs
  have hnd : πs.Nodup := elementPlaces_nodup _ Φ ts e
  have hkπ : πs[k]? = some π := prefix_getElem? (fScan_prefix R πs) hk
  have hpreF : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ρ ∈ gv ∧ MayOut w ρ (.val (.bool false)) := by
    intro j hj ρ hρ
    have hjF : (fScan R πs)[j]? = some ρ := by
      have hjl : j < (fScan R πs).length := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        omega
      rw [fScan_get hjl, hρ]
    have hg : ρ ∈ gv := hpre ρ (getElem?_mem_take hj hjF)
    exact ⟨hg, (rep_mayBool (hEx ρ hg) false).mp (fScan_mayBool hk j hj ρ hρ)⟩
  have hπl : π ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hkπ)
  have hπp : π ∉ πs.take k := not_mem_take_of_nodup hnd hkπ
  obtain ⟨t, ht, hπt⟩ := elementPlaces_at hkπ
  set M := findM Φ l v (πs.take k) (fun _ => none) (fun ρ => finalWitness w.ctx ρ) with hMdef
  have hMπ : M π = some (finalWitness w.ctx π) := by simp [M, findM, hπl, hπp]
  have htail : Finds w.ctx M (.find l e) Φ e (1 + k) (ts.drop k) [π] (finalWitness w.ctx π) := by
    obtain ⟨hkl, hkt⟩ := List.getElem?_eq_some_iff.mp ht
    rw [List.drop_eq_getElem_cons hkl, hkt]
    rw [hπt] at hMπ ⊢
    exact .other hMπ (finalWitness_noValue _ _)
  have hF := finds_false_prefix (c := w.ctx) (M := M) k ts 1 (fun j hj ρ hρ => by
      rw [← elementPlaces_eq] at hρ
      have hρl : ρ ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? hρ)
      have hm : ρ ∈ πs.take k := getElem?_mem_take hj hρ
      simp [M, findM, hρl, hm]) htail
  rw [← elementPlaces_eq] at hF
  have hs : Step w.ctx M ⟨Φ, .find l e⟩ (⟨Φ, l⟩ :: (πs.take k ++ [π])) (finalWitness w.ctx π) :=
    Step.find (by simp [M, findM]) hv hF
  have hlen : (πs.take k).length = k := by
    simp only [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hkπ).1
    omega
  refine ⟨M, _, _, k + 1, hs, by simp [hlen], ?_⟩
  intro j hj r o' hr hM
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp only [M, findM, ↓reduceIte, Option.some.injEq] at hM
    exact (hpin o').mpr hM.symm
  · simp only [List.getElem?_cons_succ] at hr
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)] at hr
    obtain ⟨-, hmf⟩ := hpreF j (by omega) r hr
    have hrl : r ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hr)
    have hrp : r ∈ πs.take k := getElem?_mem_take (by omega) hr
    simp only [M, findM, hrl, hrp, ↓reduceIte, Option.some.injEq] at hM
    rw [← hM]
    exact hmf

theorem findM_some (Φ : Ir.Frame) (l : Expr) (v : Value) (pre : List Place)
    (extra : Place → Option Outcome) (fill : Place → Outcome) (ρ : Place) :
    ∃ o, findM Φ l v pre extra fill ρ = some o := by
  unfold findM
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **The element of `find` forced** (`PendAt`): after the list, the conditions before it, which
may be `false`, and its condition, which may be `true`. -/
theorem find_readB {gv : List Place} {R : Place → ARec} (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hv : v.asList? = some ts) (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) {k : Nat} {π : Place}
    (hall : ∀ ρ ∈ fScan R (elementPlaces (.find l e) Φ ts e), ρ ∈ gv)
    (hk : PendAt (findPrefix ((elementPlaces (.find l e) Φ ts e).map fun ρ => (R ρ).rep)) ts k π) :
    AStepReadIf w ⟨Φ, .find l e⟩ π := by
  intro _
  set πs := elementPlaces (.find l e) Φ ts e with hπs
  have hnd : πs.Nodup := elementPlaces_nodup _ Φ ts e
  obtain ⟨a, e', Ψ, ha, hat, htk, rfl⟩ := hk
  rw [← fScan_map, List.getElem?_map] at ha
  obtain ⟨c, hcF, hca⟩ := Option.map_eq_some_iff.mp ha
  have hkc : πs[k]? = some c := prefix_getElem? (fScan_prefix R πs) hcF
  have hcg : c ∈ gv := hall c (List.mem_of_getElem? hcF)
  have hcT : MayOut w c (.val (.bool true)) := (rep_mayBool (hEx c hcg) true).mp (hca ▸ hat)
  have hpreF : ∀ j < k, ∀ ρ, πs[j]? = some ρ → MayOut w ρ (.val (.bool false)) := by
    intro j hj ρ hρ
    have hjl : j < (fScan R πs).length := by
      have := (List.getElem?_eq_some_iff.mp hcF).1
      omega
    have hjF : (fScan R πs)[j]? = some ρ := by rw [fScan_get hjl, hρ]
    exact (rep_mayBool (hEx ρ (hall ρ (List.mem_of_getElem? hjF))) false).mp
      (fScan_mayBool hcF j hj ρ hρ)
  have hcl : c ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hkc)
  have hcp : c ∉ πs.take k := not_mem_take_of_nodup hnd hkc
  obtain ⟨t, ht, hct⟩ := elementPlaces_at hkc
  rw [htk, Option.some.injEq] at ht
  subst ht
  set M := findM Φ l v (πs.take k) (fun ρ => if ρ = c then some (.val (.bool true)) else none)
    (fun ρ => finalWitness w.ctx ρ) with hMdef
  have hMc : M c = some (.val (.bool true)) := by simp [M, findM, hcl, hcp]
  obtain ⟨oπ, hMπ⟩ := findM_some Φ l v (πs.take k)
    (fun ρ => if ρ = c then some (.val (.bool true)) else none) (fun ρ => finalWitness w.ctx ρ)
    ⟨Ψ, e'⟩
  have htail : Finds w.ctx M (.find l e) Φ e (1 + k) (ts.drop k) [c, ⟨Ψ, e'⟩] oπ := by
    obtain ⟨hkl, hkt⟩ := List.getElem?_eq_some_iff.mp htk
    rw [List.drop_eq_getElem_cons hkl, hkt]
    rw [hct] at hMc ⊢
    exact .isTrue hMc (.pending hMπ)
  have hF := finds_false_prefix (c := w.ctx) (M := M) k ts 1 (fun j hj ρ hρ => by
      rw [← elementPlaces_eq] at hρ
      have hρl : ρ ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? hρ)
      have hm : ρ ∈ πs.take k := getElem?_mem_take hj hρ
      simp [M, findM, hρl, hm]) htail
  rw [← elementPlaces_eq] at hF
  have hs : Step w.ctx M ⟨Φ, .find l e⟩ (⟨Φ, l⟩ :: (πs.take k ++ [c, ⟨Ψ, e'⟩])) oπ :=
    Step.find (by simp [M, findM]) hv hF
  have hlen : (πs.take k).length = k := by
    simp only [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hkc).1
    omega
  refine ⟨M, _, _, k + 2, hs, by simp [hlen], ?_⟩
  intro j hj r o' hr hM
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp only [M, findM, ↓reduceIte, Option.some.injEq] at hM
    exact (hpin o').mpr hM.symm
  · simp only [List.getElem?_cons_succ] at hr
    by_cases hjk : j < k
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hjk] at hr
      have hrl : r ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? hr)
      have hrp : r ∈ πs.take k := getElem?_mem_take hjk hr
      simp only [M, findM, hrl, hrp, ↓reduceIte, Option.some.injEq] at hM
      rw [← hM]
      exact hpreF j hjk r hr
    · have hj' : j = k := by omega
      subst hj'
      rw [List.getElem?_append_right (by omega), hlen] at hr
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      rw [hMc, Option.some.injEq] at hM
      rw [← hM]
      exact hcT

/-- **The error of `find`** (`FindErr`): a condition looked at or the element forced, nothing added
to `more`. -/
theorem find_errPost {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {more : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (h : FindErr nodes heap' gv R (elementPlaces (.find l e) Φ ts e) ts q) :
    AStepErrPost nodes w ⟨Φ, .find l e⟩ heap' more more q := by
  obtain ⟨π, hq, -, hA | ⟨hall, k, hk, -⟩⟩ := h
  · obtain ⟨k, hk, hpre⟩ := hA
    exact errPost_one hq (Or.inr ⟨listOp_notElement rfl, body_hc rfl hch,
      find_readA hEx hv hpin hk hpre⟩)
  · exact errPost_one hq (Or.inr ⟨listOp_notElement rfl, body_hc rfl hch,
      find_readB hEx hv hpin hall hk⟩)

/-! ## `any`, `all` -/

/-- Places read in order up to `k`, each before it not deciding, `k` deciding. -/
theorem gj_prefix {M : Memo} {b : Bool} :
    ∀ (ps : List Place) (k : Nat) {π : Place},
    (∀ j < k, ∀ ρ, ps[j]? = some ρ → ∃ o, M ρ = some o ∧ o.IsBool b = false) →
    ps[k]? = some π → (∃ o, M π = some o ∧ o.IsBool b = true) →
    ∃ os, GetJunction M b ps (ps.take k ++ [π]) os
  | [], k, π, _, h, _ => by simp at h
  | ρ :: ps, 0, π, _, h, ⟨o, hM, hb⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[o], by simpa using GetJunction.hit (ps := ps) hM hb⟩
  | ρ :: ps, k + 1, π, hpre, h, hπ => by
    obtain ⟨o, hM, hb⟩ := hpre 0 (by omega) ρ rfl
    obtain ⟨os, hos⟩ := gj_prefix ps k (fun j hj ρ' h' => hpre (j + 1) (by omega) ρ' h')
      (by simpa using h) hπ
    exact ⟨o :: os, by simpa using GetJunction.next hM hb hos⟩

/-- A condition looked at by `any` or `all` comes after conditions that may not decide. -/
theorem jScan_mayNot {b : Bool} {R : Place → ARec} : ∀ {ps : List Place} {k : Nat} {π : Place},
    (jScan b R ps)[k]? = some π → ∀ j < k, ∀ ρ, ps[j]? = some ρ → (R ρ).rep.mayNot b = true
  | [], k, π, h => by simp [jScan] at h
  | ρ0 :: ps, k, π, h => by
    intro j hj ρ hρ
    simp only [jScan] at h
    by_cases hb : (R ρ0).rep.mayNot b = true
    · simp only [hb, ↓reduceIte] at h
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
        subst hρ
        exact hb
      · rcases k with _ | k
        · omega
        · exact jScan_mayNot (by simpa using h) j (by omega) ρ (by simpa using hρ)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases k with _ | k
      · omega
      · simp at h

/-- The memo of a run of `any` or `all` that reads up to `π`, deciding at `π`. -/
noncomputable def jM (w : World) (Φ : Ir.Frame) (l : Expr) (v : Value) (π : Place) (b : Bool) :
    Memo := fun ρ =>
  if ρ = ⟨Φ, l⟩ then some (.val v) else
  if ρ = π then some (.val (.bool b)) else
  if h : ∃ o, MayOut w ρ o ∧ o.IsBool b = false then some (Classical.choose h) else
  some (finalWitness w.ctx ρ)

/-- **A condition of `any` or `all` looked at** (`jScan`) after conditions given that may not decide:
read after the list and those conditions. -/
theorem junction_read {gv : List Place} {R : Place → ARec} {b : Bool}
    (hx : (x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false))
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) {k : Nat} {π : Place}
    (hk : (jScan b R (elementPlaces x Φ ts e))[k]? = some π)
    (hpre : ∀ ρ ∈ (jScan b R (elementPlaces x Φ ts e)).take k, ρ ∈ gv) :
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (j : Nat), Step w.ctx M ⟨Φ, x⟩ rs o ∧
      rs[j]? = some π ∧ ∀ i < j, ∀ r o', rs[i]? = some r → M r = some o' → MayOut w r o' := by
  set πs := elementPlaces x Φ ts e with hπs
  have hnd : πs.Nodup := elementPlaces_nodup _ Φ ts e
  have hkπ : πs[k]? = some π := prefix_getElem? (jScan_prefix b R πs) hk
  have hjl : ∀ j < k, j < (jScan b R πs).length := fun j hj => by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  have hnot : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, MayOut w ρ o ∧ o.IsBool b = false := by
    intro j hj ρ hρ
    have hjF : (jScan b R πs)[j]? = some ρ := by
      rw [prefix_getElem? (jScan_prefix b R πs) (List.getElem?_eq_getElem (hjl j hj))] at hρ
      rw [List.getElem?_eq_getElem (hjl j hj), hρ]
    have hg : ρ ∈ gv := hpre ρ (getElem?_mem_take hj hjF)
    exact (rep_mayNot (hEx ρ hg) b).mp (jScan_mayNot hk j hj ρ hρ)
  have hπl : π ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hkπ)
  set M := jM w Φ l v π b with hMdef
  have hMpre : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, M ρ = some o ∧ MayOut w ρ o ∧
      o.IsBool b = false := by
    intro j hj ρ hρ
    have hρl : ρ ≠ ⟨Φ, l⟩ := fun h => not_mem_elementPlaces _ Φ ts e l
      (h ▸ List.mem_of_getElem? hρ)
    have hρπ : ρ ≠ π := getElem?_ne_of_nodup hnd hρ hkπ (by omega)
    have hh := hnot j hj ρ hρ
    refine ⟨Classical.choose hh, by simp [M, jM, hρl, hρπ, hh], (Classical.choose_spec hh).1,
      (Classical.choose_spec hh).2⟩
  obtain ⟨os, hos⟩ := gj_prefix (M := M) (b := b) πs k
    (fun j hj ρ hρ => by
      obtain ⟨o, hM, -, hb⟩ := hMpre j hj ρ hρ
      exact ⟨o, hM, hb⟩) hkπ
    ⟨.val (.bool b), by simp [M, jM, hπl], by simp [Outcome.IsBool]⟩
  have hMl : M ⟨Φ, l⟩ = some (.val v) := by simp [M, jM]
  obtain ⟨o, ho, -⟩ := junction_some b os
  have hs : Step w.ctx M ⟨Φ, x⟩ (⟨Φ, l⟩ :: (πs.take k ++ [π])) o := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Step.any hMl hv hos ho
    · exact Step.all hMl hv hos ho
  have hlen : (πs.take k).length = k := by
    simp only [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hkπ).1
    omega
  refine ⟨M, _, o, k + 1, hs, by simp [hlen], ?_⟩
  intro j hj r o' hr hM
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    rw [hMl, Option.some.injEq] at hM
    exact (hpin o').mpr hM.symm
  · simp only [List.getElem?_cons_succ] at hr
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)] at hr
    obtain ⟨o'', hM'', hmo, -⟩ := hMpre j (by omega) r hr
    rw [hM'', Option.some.injEq] at hM
    exact hM ▸ hmo

/-! ## `over_list` and `body_operator` -/

/-- **The error of `over_list`** is `AStepErrPost`: the list pinned to `v` and not changed. -/
theorem overErr_errPost {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {more more' : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hLB : ListBody x l e) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (h : OverErr nodes heap' gv R Φ x l e ts more more' q) :
    AStepErrPost nodes w ⟨Φ, x⟩ heap' more more' q := by
  have he : ¬ (⟨Φ, x⟩ : Place).IsElement :=
    listOp_notElement (bodyOp_listOf (listBody_bodyOp hLB))
  have hc := body_hc (w := w) (Φ := Φ) (listBody_bodyOp hLB) hch
  rcases h with ⟨hX, miss, hmiss, hhd, hm⟩ | ⟨rfl, rfl, hF⟩ | ⟨b, hx, rfl, k, π, qs, hk, -, hpre, hqs, hq⟩
  · exact ew_errPost hX hv hpin hch hmiss hhd hm
  · exact find_errPost hEx hv hpin hch hF
  · obtain ⟨σ, hσ, hσq⟩ := Lists.forall₂_getElem?_left hqs hq
    have hkπ : (elementPlaces x Φ ts e)[k]? = some π :=
      prefix_getElem? (jScan_prefix b R _) hk
    rw [hkπ, Option.some.injEq] at hσ
    subst hσ
    exact errPost_one hσq (Or.inr ⟨he, hc, fun _ => junction_read hx hEx hv hpin hk hpre⟩)

/-- **The error of `body_operator`** (`BodyErr`) is `AStepErrPost`. At `map`, the premises of the
search (`MapPrem`) and the list not changed. -/
theorem bodyErr_errPost {Lm : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {A : Annotations} {LL : Limits} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {more : alloc.vec.Vec eval.outcome.Place}
    {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place} {lI : Usize} {Hb Sz : Nat}
    {r : core.result.Result eval.query.astep.AResult eval.outcome.Place × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩) (hb : x.bodyOp? = some (l, e))
    (hpu : (⟨Φ, l⟩ : Place) ∈ gv → ¬ MayBePresent w ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hMap : x = .map l e → MapPrem Lm Lim look place w A LL nodes heap gv R ⟨Φ, x⟩ more Hb Sz ∧
      ¬ w.Changes ⟨Φ, l⟩)
    (h : BodyErr nodes heap depths more gv R Lm Φ x l e place lI r q) :
    AStepErrPost nodes w ⟨Φ, x⟩ r.2.1 more r.2.2.2 q := by
  rcases h with ⟨rfl, -, hr⟩ | ⟨⟨b, rfl⟩, hpost⟩ | ⟨⟨hLB, hρl⟩, v, ts, hv1, hts, hov⟩
  · rw [hr]
    exact list_errPost (bodyOp_listOf hb) hrho
  · simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨⟨H, hN, -, hps, hR, -, -, hfx, hc, hS, -, HW, hRF, hgs, hgπ, -⟩, hch⟩ := hMap rfl
    have hm : Lm.m = .pass := H.modeEq
    subst hN hps hR
    exact searchMap_errPost HW hRF hm hfx hc hS hEx hgs hgπ hch hpost q rfl
  · have hA := hEx _ hρl
    have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
      rw [repLists_top hA hm] at hv1
      cases hv1
    have hmv : MayOut w ⟨Φ, l⟩ (.val v) := ((mem_repLists hA hnt v).mp (by simp [hv1])).2
    have hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v := fun o =>
      ⟨fun ho => hpu hρl hnt o _ ho hmv, fun h => h ▸ hmv⟩
    exact overErr_errPost hLB hEx hts hpin (fun hc => hnt (hfix _ hc)) hov

/-- **The error of `body_operator`** (`BodyErr`) is `AStepErrPost`, whether or not the list of a
`map` may change: at `map`, the premises of the search (`MapPrem`) alone (`searchMap_errPost'`). -/
theorem bodyErr_errPost' {Lm : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {A : Annotations} {LL : Limits} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {more : alloc.vec.Vec eval.outcome.Place}
    {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place} {lI : Usize} {Hb Sz : Nat}
    {r : core.result.Result eval.query.astep.AResult eval.outcome.Place × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩) (hb : x.bodyOp? = some (l, e))
    (hpu : (⟨Φ, l⟩ : Place) ∈ gv → ¬ MayBePresent w ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hMap : x = .map l e → MapPrem Lm Lim look place w A LL nodes heap gv R ⟨Φ, x⟩ more Hb Sz)
    (h : BodyErr nodes heap depths more gv R Lm Φ x l e place lI r q) :
    AStepErrPost nodes w ⟨Φ, x⟩ r.2.1 more r.2.2.2 q := by
  rcases h with ⟨rfl, -, hr⟩ | ⟨⟨b, rfl⟩, hpost⟩ | ⟨⟨hLB, hρl⟩, v, ts, hv1, hts, hov⟩
  · rw [hr]
    exact list_errPost (bodyOp_listOf hb) hrho
  · simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨H, hN, -, hps, hR, -, -, hfx, hc, hS, -, HW, hRF, hgs, hgπ, -⟩ := hMap rfl
    have hm : Lm.m = .pass := H.modeEq
    subst hN hps hR
    exact searchMap_errPost' HW hRF hm hfx hc hS hEx hgs hgπ hpost q rfl
  · have hA := hEx _ hρl
    have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
      rw [repLists_top hA hm] at hv1
      cases hv1
    have hmv : MayOut w ⟨Φ, l⟩ (.val v) := ((mem_repLists hA hnt v).mp (by simp [hv1])).2
    have hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v := fun o =>
      ⟨fun ho => hpu hρl hnt o _ ho hmv, fun h => h ▸ hmv⟩
    exact overErr_errPost hLB hEx hts hpin (fun hc => hnt (hfix _ hc)) hov

/-! ## `end` -/

/-- **The error of `end`** is `AStepErrPost`: the list, the error of the search, or the end element
forced after the list. -/
theorem endErr_errPost {L : LoopEnv} {A : Annotations} {LL : Limits} {first : Bool}
    {place : eval.outcome.Place} {lI : Usize} {depths : eval.query.table.DepthTable}
    {more : alloc.vec.Vec eval.outcome.Place}
    {r : (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (HW : TS.Hyp w A LL) (hRF : TS.RowsFixed w) (hm : L.m = .pass) (hfx : L.fixedL = [])
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, endX first l⟩)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, endX first l⟩)
    (hrho : PlaceRep L.nodes L.heap0 { place with expr := lI } ⟨Φ, l⟩)
    (h : (q = { place with expr := lI } ∧ (⟨Φ, l⟩ : Place) ∉ L.ps ∧
        r.2 = (L.heap0, depths, more)) ∨
      SearchPost L more (.Err q, r.2.1, r.2.2.1, r.2.2.2) ∨
      (r.2.2.2 = more ∧ ∃ j ρ, EPend first (repLists (L.R ⟨Φ, l⟩).rep) j ρ ∧ ρ ∉ L.ps ∧
        PlaceRep L.nodes r.2.1 q ρ ∧
        (∀ j' ρ', j' < j → EPend first (repLists (L.R ⟨Φ, l⟩).rep) j' ρ' → ρ' ∈ L.ps) ∧
        (⟨Φ, l⟩ : Place) ∈ L.ps)) :
    AStepErrPost L.nodes w ⟨Φ, endX first l⟩ r.2.1 more r.2.2.2 q := by
  rcases h with ⟨rfl, -, hr⟩ | hpost | ⟨hr, j, ρ, ⟨v', e', Ψ, hj, hend, rfl⟩, -, hq, -, hρl⟩
  · rw [hr]
    exact list_errPost (endX_listOf first l) hrho
  · exact searchEnd_errPost HW hRF hm hfx hc hS hA hgs hgπ hpost q rfl
  · rw [hr]
    have hAl := hA _ hρl
    have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hmp => by
      rw [repLists_top hAl hmp] at hj
      cases hj
    have hmv : MayOut w ⟨Φ, l⟩ (.val v') :=
      ((mem_repLists hAl hnt v').mp (List.mem_of_getElem? hj)).2
    let M : Memo := fun r => some (if r = ⟨Φ, l⟩ then .val v' else finalWitness w.ctx r)
    have hMl : M ⟨Φ, l⟩ = some (.val v') := by simp [M]
    have hs := end_step_forced (c := w.ctx) hMl hend (Forces.pending (M := M) rfl)
    have hcE : ∀ l' b, (⟨Φ, endX first l⟩ : Place).expr.bodyOp? = some (l', b) →
        ¬ w.Changes ⟨(⟨Φ, endX first l⟩ : Place).frame, l'⟩ := by
      intro l' b hb
      cases first <;> simp [endX, Expr.bodyOp?] at hb
    refine errPost_one hq (Or.inr ⟨end_notElement, hcE,
      fun _ => ⟨M, _, _, 1, hs, rfl, fun i hi r o' hr' hM => ?_⟩⟩)
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
    subst hr'
    rw [hMl, Option.some.injEq] at hM
    exact hM ▸ hmv

end

end Lemma.Link.QueryLists
